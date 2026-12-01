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

import Cedar.SymCC.Symbolizer
import Cedar.SymCC.TypedCompiler
import Cedar.TPE.Residual

/-!
Symbolic compilation of typed partial-evaluation residuals. Computed values use
the existing type-directed symbolizer, and explicit errors become typed `none`
terms. The remaining nodes use the expression compiler's existing rules.
-/

namespace Cedar.SymCC

open Cedar.Data Cedar.Spec Cedar.Validation Factory

/-- Compile a computed value using its residual type annotation. -/
def compileValue (v : Value) (ty : CedarType) : Result Term :=
  match v.symbolize? ty with
  | .some t => .ok (.some t)
  | .none => .error .typeError

/--
Compile a residual without erasing its type annotations or re-parsing computed
values. The caller must establish well-typedness and well-formedness of the
residual, its type annotations, and the symbolic environment.
-/
def compileResidual (x : Residual) (εnv : SymEnv) : Result Term := do
  match x with
  | .val v ty => compileValue v ty
  | .error ty => .ok (.none (TermType.ofType ty))
  | .var v _ => compileVar v εnv.request
  | .ite x₁ x₂ x₃ _ =>
    compileIf (← compileResidual x₁ εnv) (compileResidual x₂ εnv) (compileResidual x₃ εnv)
  | .and x₁ x₂ _ =>
    compileAnd (← compileResidual x₁ εnv) (compileResidual x₂ εnv)
  | .or x₁ x₂ _ =>
    compileOr (← compileResidual x₁ εnv) (compileResidual x₂ εnv)
  | .unaryApp op₁ x₁ _ =>
    let t₁ ← compileResidual x₁ εnv
    ifSome t₁ (← compileApp₁ op₁ (option.get t₁))
  | .binaryApp .eq (.val v₁ _) (.val v₂ _) _ =>
    .ok (.some (.bool (v₁ = v₂)))
  | .binaryApp op₂ x₁ x₂ _ =>
    let t₁ ← compileResidual x₁ εnv
    let t₂ ← compileResidual x₂ εnv
    ifSome t₁ (ifSome t₂ (← compileApp₂ op₂ (option.get t₁) (option.get t₂) εnv.entities))
  | .hasAttr x a _ =>
    let t ← compileResidual x εnv
    ifSome t (← compileHasAttr (option.get t) a εnv.entities)
  | .extHasAttr x a as _ =>
    let t ← compileResidual x εnv
    compileExtHasAttr t (a :: as) εnv.entities
  | .getAttr x a _ =>
    let t ← compileResidual x εnv
    ifSome t (← compileGetAttr (option.get t) a εnv.entities)
  | .set xs ty =>
    let ts ← xs.mapM₁ (λ ⟨x₁, _⟩ => compileResidual x₁ εnv)
    match ty with
    | .set ty => compileSetWithType ts (TermType.ofType ty)
    | _ => .error .typeError
  | .record axs _ =>
    let ats ← axs.mapM₂ (λ ⟨(a₁, x₁), _⟩ => do .ok (a₁, ← compileResidual x₁ εnv))
    compileRecord ats
  | .call xfn xs _ =>
    let ts ← xs.mapM₁ (λ ⟨x₁, _⟩ => compileResidual x₁ εnv)
    compileCall xfn ts
termination_by x
decreasing_by
  all_goals
    simp_wf
    rename_i h
    try have := List.sizeOf_lt_of_mem h
    try simp at h
    omega

end Cedar.SymCC
