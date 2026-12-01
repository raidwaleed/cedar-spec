/-
 Copyright Cedar Contributors

 Licensed under the Apache License, Version 2.0 (the "License");
 you may not use this file except in compliance with the License.
 You may obtain a copy of the License at

      https://www.apache.org/licenses/LICENSE-2.0

 Unless required by applicable law or agreed to in writing, software
 distributed under the License is distributed on an "AS IS" BASIS,
 WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 See the License for the specific language governing permissions and
 limitations under the License.
-/

import Cedar.SymCC.ResidualCompiler
import UnitTest.Run

namespace UnitTest.ResidualCompiler

open Cedar.Data Cedar.Spec Cedar.SymCC Cedar.Validation

/-- Compare closed residuals with the concrete interpreter, including error outcomes and types. -/
private def checkResidual (name : String) (r : Residual) : TestCase IO :=
  test name ⟨λ _ => do
    match compileResidual r default with
    | .error e => pure (.error s!"compilation failed: {reprArg e}")
    | .ok t =>
      match ← checkEq t.typeOf (.option (TermType.ofType r.typeOf)) with
      | .error msg => pure (.error msg)
      | .ok () =>
        let expected := (r.evaluate default default).toOption
        match t with
        | .some value =>
          match value.value? with
          | .some v => checkEq (.some v) expected
          | .none => pure (.error s!"compiled value is not concrete: {reprArg value}")
        | .none _ => checkEq (.none : Option Value) expected
        | _ => pure (.error s!"compiled outcome is not concrete: {reprArg t}")⟩

private def int (i : Int64) : Residual := .val (.prim (.int i)) .int
private def bool (b : Bool) : Residual := .val (.prim (.bool b)) (.bool .anyBool)
private def emptySet (ty : CedarType) : Residual := .val (.set Set.empty) (.set ty)

private def decimal (s : String) : Residual :=
  .val (.ext (.decimal (Ext.Decimal.decimal s).get!)) (.ext .decimal)

private def optionalRecordType : CedarType :=
  .record (Map.make [("count", .required .int), ("label", .optional .string)])

private def absentOptional : Residual :=
  .val (.record (Map.make [("count", .prim (.int 7))])) optionalRecordType

private def presentOptional : Residual :=
  .val (.record (Map.make [("count", .prim (.int 7)), ("label", .prim (.string "yes"))]))
    optionalRecordType

def tests : List (TestSuite IO) := [
  suite "SymCC.ResidualCompiler" [
    checkResidual "integer value" (int 42),
    checkResidual "singleton Boolean annotation" (.val (.prim (.bool true)) (.bool .tt)),
    checkResidual "string value" (.val (.prim (.string "residual")) .string),
    checkResidual "computed empty integer set" (emptySet .int),
    checkResidual "computed empty string set" (emptySet .string),
    checkResidual "computed nested empty set"
      (.val (.set (Set.make [.set Set.empty])) (.set (.set .int))),
    checkResidual "computed integer set"
      (.val (.set (Set.make [.prim (.int 1), .prim (.int 2)])) (.set .int)),
    checkResidual "computed decimal" (decimal "1.2500"),
    checkResidual "computed IP address"
      (.val (.ext (.ipaddr (Ext.IPAddr.ip "192.0.2.1/24").get!)) (.ext .ipAddr)),
    checkResidual "computed datetime"
      (.val (.ext (.datetime (Ext.Datetime.parse "2025-01-01T00:00:00Z").get!)) (.ext .datetime)),
    checkResidual "computed duration"
      (.val (.ext (.duration (Ext.Datetime.Duration.parse "1h").get!)) (.ext .duration)),
    checkResidual "absent optional record field" absentOptional,
    checkResidual "present optional record field" presentOptional,
    checkResidual "typed integer error" (.error .int),
    checkResidual "typed record error" (.error optionalRecordType),
    checkResidual "empty sets with different element annotations compare equal"
      (.binaryApp .eq (emptySet .int) (emptySet .string) (.bool .anyBool)),
    checkResidual "computed primitive values with different types compare unequal"
      (.binaryApp .eq (int 1) (bool true) (.bool .anyBool)),
    checkResidual "empty records with different optional annotations compare equal"
      (.binaryApp .eq
        (.val (.record Map.empty) (.record Map.empty))
        (.val (.record Map.empty) (.record (Map.make [("label", .optional .string)])))
        (.bool .anyBool)),
    checkResidual "false and error short circuits"
      (.and (bool false) (.error (.bool .anyBool)) (.bool .anyBool)),
    checkResidual "true or error short circuits"
      (.or (bool true) (.error (.bool .anyBool)) (.bool .anyBool)),
    checkResidual "true and error propagates"
      (.and (bool true) (.error (.bool .anyBool)) (.bool .anyBool)),
    checkResidual "conditional ignores unselected error"
      (.ite (bool false) (.error .int) (int 1) .int),
    checkResidual "conditional propagates condition error"
      (.ite (.error (.bool .anyBool)) (int 1) (int 2) .int),
    checkResidual "computed record attribute"
      (.getAttr presentOptional "count" .int),
    checkResidual "absent optional attribute errors"
      (.getAttr absentOptional "label" .string),
    checkResidual "absent optional has attribute is false"
      (.hasAttr absentOptional "label" (.bool .anyBool)),
    checkResidual "empty set expression" (.set [] (.set .int)),
    checkResidual "error in set element"
      (.set [int 1, .error .int] (.set .int)),
    checkResidual "error in record field"
      (.record [("count", .error .int)] (.record (Map.make [("count", .required .int)]))),
    checkResidual "arithmetic with computed integers"
      (.binaryApp .add (int 2) (int 3) .int),
    checkResidual "extension call with computed decimals"
      (.call .lessThan [decimal "1.2500", decimal "2.5000"] (.bool .anyBool)),
    test "incompatible value and collection annotation is rejected"
      ⟨λ _ => checkEq (compileValue (.set Set.empty) .int) (.error .typeError)⟩
  ]
]

end UnitTest.ResidualCompiler
