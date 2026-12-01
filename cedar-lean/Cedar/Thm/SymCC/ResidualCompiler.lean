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
import Cedar.Thm.SymCC.Symbolizer
import Cedar.Thm.SymCC.Term.Same

/-!
Correctness of computed values, explicit errors, and comparisons of computed
values in residual compilation, reusing the type-directed symbolizer's
round-trip guarantees.
-/

namespace Cedar.Thm

open Cedar.Data Cedar.Spec Cedar.SymCC Cedar.SymCC.Factory Cedar.Validation

/-- Computed residual values compile to literals with the same concrete value and type. -/
theorem compileValue_correct {Γ : TypeEnv} {entities : Entities} {v : Value} {ty : CedarType} :
  Γ.WellFormed →
  ty.WellFormed Γ →
  v.WellFormed entities →
  InstanceOfType Γ v ty →
  ∃ t : Term,
    compileValue v ty = .ok (.some t) ∧
    t.value? = .some v ∧ t.typeOf = TermType.ofType ty ∧ t.isLiteral
:= by
  intro hwΓ hwty hwv hwt
  have ⟨t, hs, hv⟩ := value?_symbolize?_id hwΓ hwty hwv hwt
  exact ⟨t, by simp [compileValue, hs], hv,
    value_symbolize?_well_typed hwty hwt hs, value_symbolize?_is_lit hs⟩

/-- Compiling a well-formed computed value preserves evaluation, type, and well-formedness. -/
theorem compileResidual_val_correct {Γ : TypeEnv} {env : Env} {v : Value} {ty : CedarType} :
  InstanceOfWellFormedEnvironment env.request env.entities Γ →
  ty.WellFormed Γ →
  v.WellFormed env.entities →
  InstanceOfType Γ v ty →
  ∃ t : Term,
    compileResidual (.val v ty) (SymEnv.ofEnv Γ) = .ok t ∧
    t.WellFormed (SymEnv.ofEnv Γ).entities ∧
    t.typeOf = .option (TermType.ofType ty) ∧
    Residual.evaluate (.val v ty) env.request env.entities ∼ t
:= by
  intro henv hwty hwv hwt
  have ⟨t, hs, hv⟩ := value?_symbolize?_id henv.left hwty hwv hwt
  have hw := value_symbolize?_wf henv hwty hwv hwt hs
  have ht := value_symbolize?_well_typed hwty hwt hs
  refine ⟨.some t, ?_, Term.WellFormed.some_wf hw, ?_, ?_⟩
  · simp [compileResidual, compileValue, hs]
  · simp [ht]
  · simp only [Residual.evaluate, same_ok_some_iff, same_values_def]
    exact hv

theorem compileResidual_error (ty : CedarType) (εnv : SymEnv) :
  compileResidual (.error ty) εnv = .ok (.none (TermType.ofType ty))
:= by
  simp [compileResidual]

/-- Explicit residual errors have the same error outcome as their compiled typed `none`. -/
theorem compileResidual_error_evaluate (ty : CedarType) (req : Request) (es : Entities) :
  Residual.evaluate (.error ty) req es ∼ Term.none (TermType.ofType ty)
:= by
  simp only [Residual.evaluate]
  exact same_error_implied_by (by decide)

/-- Error terms are well formed when their annotated type is valid. -/
theorem compileResidual_error_well_typed {Γ : TypeEnv} {ty : CedarType} :
  Γ.WellFormed →
  ty.WellFormed Γ →
  ∃ t : Term,
    compileResidual (.error ty) (SymEnv.ofEnv Γ) = .ok t ∧
    t.WellFormed (SymEnv.ofEnv Γ).entities ∧
    t.typeOf = .option (TermType.ofType ty)
:= by
  intro hwΓ hwty
  exact ⟨_, compileResidual_error _ _, Term.WellFormed.none_wf (ofType_wf hwΓ hwty), by simp⟩

/-- Computed values are compared as Cedar values, independently of their annotations. -/
theorem compileResidual_eq_values (v₁ v₂ : Value) (ty₁ ty₂ ty : CedarType) (εnv : SymEnv) :
  compileResidual (.binaryApp .eq (.val v₁ ty₁) (.val v₂ ty₂) ty) εnv =
    .ok (.some (.bool (v₁ = v₂)))
:= by
  simp [compileResidual]

/-- Constant folding preserves dynamic value equality, including differently typed empty sets. -/
theorem compileResidual_eq_values_evaluate
  (v₁ v₂ : Value) (ty₁ ty₂ ty : CedarType) (req : Request) (es : Entities) :
  Residual.evaluate (.binaryApp .eq (.val v₁ ty₁) (.val v₂ ty₂) ty) req es ∼
    Term.some (.bool (v₁ = v₂))
:= by
  simp only [Residual.evaluate, Except.bind_ok, apply₂]
  exact same_ok_bool

/-- The folded comparison is a well-formed Boolean result in any symbolic environment. -/
theorem compileResidual_eq_values_well_typed
  (v₁ v₂ : Value) (ty₁ ty₂ : CedarType) (εnv : SymEnv) :
  ∃ t : Term,
    compileResidual (.binaryApp .eq (.val v₁ ty₁) (.val v₂ ty₂) (.bool .anyBool)) εnv = .ok t ∧
    t.WellFormed εnv.entities ∧ t.typeOf = .option .bool
:= by
  exact ⟨_, compileResidual_eq_values _ _ _ _ _ _, Term.WellFormed.some_wf wf_bool, by simp⟩

end Cedar.Thm
