import ConvexGraph.Adapted

/-! # §5. 最高次齐次式在整数方向上的值 -/

open ConvexGraph.Adapted

namespace ConvexGraph.Packing

/-- 只保留总次数恰好为 e 的单项式。 -/
def leadingValue {e : ℕ} (φ : Idx e → ℤ) (r s : ℤ) : ℤ :=
  ∑ i : Idx e, if i.val.1 + i.val.2 = e then φ i * r ^ i.val.1 * s ^ i.val.2 else 0

end ConvexGraph.Packing
