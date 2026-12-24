module

public import DCH.Splitter.ProbeFill
import Mathlib.Tactic

/-! Build the exponential spine with the bisection trees on its two sides. The counters are scalar lengths, never addresses. Pairs are consumed through the head of the remaining stream. The terminal expansion can reuse one pair in both fields. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


def low (lo stop stride : ℕ) := min (stop-1) (lo+stride-1)
def high (lo stop stride : ℕ) := min (stop-1) (max (low lo stop stride+1) (stop-stride))

/-- At most 32 primitive operations at an expansion include arithmetic
and comparisons on lengths, reading two pairs, allocating a seven-field
node, installing its pointers and saving and returning the call frame. -/
inductive Grow : ℕ → ℕ → ℕ → List (α × α) → Node α → List (α × α) → ℕ → Prop
  | empty {lo stride src} : Grow lo lo stride src .empty src 2
  | single {lo stop stride j : ℕ} {src pair rest left i}
      (ord : lo<stop) (positive : 0<stride)
      (first : j=low lo stop stride) (last : j+1=stop)
      (take : Narrow (j-lo) src left (pair::rest) i) :
      Grow lo stop stride src (.expand pair pair left .empty .empty) rest (32+i)
  | step {lo stop stride j t : ℕ} {src a b tail next rest left center right x y z}
      (ord : lo<stop) (positive : 0<stride)
      (first : j=low lo stop stride) (more : j+1<stop) (second : t=high lo stop stride)
      (before : Narrow (j-lo) src left (a::tail) x)
      (middle : Grow (j+1) t (2*stride) tail center (b::next) y)
      (after : Narrow (stop-(t+1)) next right rest z) :
      Grow lo stop stride src (.expand a b left center right) rest (32+x+y+z)

variable {row : ℕ → α} {src : ℕ → List (α × α)} {N : ℕ}

theorem Feeds.grow (ready : Feeds row src N) (lo stop stride : ℕ)
    (ord : lo≤stop) (hi : stop≤N) (pos : 0<stride) :
    ∃time,Grow lo stop stride (src lo) (layout row lo stop stride) (src stop) time ∧
      time≤64*(stop-lo)+2 := by
  by_cases same : stop=lo
  · subst stop
    rw [layout,ite_eq_right (by omega)]
    exact ⟨_,.empty,by omega⟩
  have lt : lo<stop := by omega
  let j := low lo stop stride
  let t := high lo stop stride
  have range : lo≤j ∧ j<stop := by unfold j low;omega
  obtain ⟨x,front,fee⟩ := ready.narrow lo j range.1 (by omega)
  rw [ready j (by omega)] at front
  rw [layout,ite_eq_left lt,ite_eq_right pos.ne']
  change ∃time,Grow lo stop stride (src lo) (.expand (neighbors row j) (neighbors row t)
    (layout row lo j 0) (layout row (j+1) t (2*stride)) (layout row (t+1) stop 0)) (src stop) time ∧ _
  by_cases last : j+1=stop
  · have eq : t=j := by change min (stop-1) (max (j+1) (stop-stride))=j;omega
    have middle : layout row (j+1) t (2*stride)=.empty := by rw [layout,ite_eq_right (by omega)]
    have back : layout row (t+1) stop 0=.empty := by rw [layout,ite_eq_right (by omega)]
    rw [middle,back,eq,←last]
    exact ⟨_,.single (by omega) pos (by rw [last]) rfl front,by omega⟩
  · have between : j+1≤t ∧ t<stop := by
      change j+1≤min (stop-1) (max (j+1) (stop-stride)) ∧ min (stop-1) (max (j+1) (stop-stride))<stop
      omega
    obtain ⟨y,middle,fee'⟩ := ready.grow (j+1) t (2*stride) between.1 (by omega) (by omega)
    obtain ⟨z,back,fee''⟩ := ready.narrow (t+1) stop between.2 hi
    rw [ready t (by omega)] at middle
    exact ⟨_,.step lt pos rfl (by omega) rfl front middle back,by omega⟩
termination_by stop-lo
decreasing_by omega

end DCH.OracleArray.ProbeTree
