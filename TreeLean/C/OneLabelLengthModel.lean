import TreeLean.C.BadLengthComparison
import TreeLean.C.ResidualBudgetGrowth

namespace TreeLean.C.OneLabel

/-- The original vertex bound of `BadW` at zero-based index `i`. -/
def vertexLimit (N i : ℕ) := i + 1 + N

end TreeLean.C.OneLabel
