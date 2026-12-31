from pathlib import Path
src=Path("Line.lean").read_text()
a=src.index('  have A :=')
b=src.index('def canCover',a)
src=src[:a]+'''  unfold score
  constructor
  · have A := (cost _ a hf).1
    have B := (cost _ b hf).1
    have C := (cost _ c hf).1
    have D := (cost _ d hf).1
    have E := (cost _ e hf).1
    omega
  constructor
  · intro w
    have A := (cost _ a hf).2.1 w
    have B := (cost _ b hf).2.1 w
    have C := (cost _ c hf).2.1 w
    have D := (cost _ d hf).2.1 w
    have E := (cost _ e hf).2.1 w
    omega
  · intro w
    have A := (cost _ a hf).2.2 w
    have B := (cost _ b hf).2.2 w
    have C := (cost _ c hf).2.2 w
    have D := (cost _ d hf).2.2 w
    have E := (cost _ e hf).2.2 w
    omega

''' +src[b:]
src=src.replace('  have h4 : agree x z = 3 ∨ agree y z = 3 := by omega\n  refine ⟨?_, by omega, by omega⟩','''  have X : 2 ≤ agree x z := by
    by_contra! bad
    have hx := s.2.2 (by omega)
    have hy := t.1
    omega
  have Y : 2 ≤ agree y z := by
    by_contra! bad
    have hx := s.1
    have hy := t.2.2 (by omega)
    omega
  have h4 : agree x z = 3 ∨ agree y z = 3 := by
    by_cases a₁ : agree x z = 3
    · exact Or.inl a₁
    by_cases a₂ : agree y z = 3
    · exact Or.inr a₂
    have hx := s.2.1 (by omega)
    have hy := t.2.1 (by omega)
    omega
  refine ⟨?_, X, Y⟩''').replace('by_contra! bad','apply Nat.le_of_not_lt\n    intro bad')
Path("Repair.lean").write_text(src)
