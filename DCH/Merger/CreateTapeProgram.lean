module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateTapeInterior
public import DCH.Merger.CreateVisitBound
public import DCH.Merger.Static
import Mathlib.Tactic

/-! Construct the clipped rows between the two splice handles. The scan suppresses the closed extents and the merge reinserts the actual cutting points. A singleton face contributes one row. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay CreateShortcuts ShortcutRuns MarkerGap Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace CreateShortcuts
open ShortcutGuardScan (Ordered Increasing)
variable {l mid r : List CutGuard} {ms : List Point} {blocks : List Block}

variable {K N : Finset Shortcut} {x : ℝ} {old next : List CutGuard} {g : CutGuard}

open ShortcutGuardScan (CutHits)
variable {o : Result × List CutGuard} {p q z : Point} {parts : List (List Point)}

open ApplyShortcuts (facePoint)
namespace Tape

def tips (g : CutGuard) : List Point :=
  if g.lo<g.hi then [facePoint g.cut g.lo,facePoint g.cut g.hi] else [facePoint g.cut g.lo]

theorem tip_iff : p∈tips g ↔ ∃x,(x=g.lo ∨ x=g.hi) ∧ p=facePoint g.cut x := by
  by_cases w : g.lo<g.hi
  · simp [tips,w,or_and_right,exists_or]
  · have e := g.width.antisymm (le_of_not_gt w)
    simp [tips,e]

theorem at_tip (h : p∈tips g) : CutHits g p := by
  obtain ⟨y,tip,rfl⟩ := tip_iff.mp h
  rcases tip with rfl|rfl <;> simp [CutHits,facePoint,g.width]

theorem tips_sorted (ord : Ordered old) : Sorted (old.flatMap tips) := by
  induction old with
  | nil => exact .nil
  | cons guard tail ih =>
    obtain ⟨low,rest⟩ := List.pairwise_cons.mp ord
    rw [List.flatMap_cons]
    refine List.pairwise_append.mpr ⟨?_,ih rest,?_⟩
    · by_cases w : guard.lo<guard.hi <;> simp [tips,w,facePoint]
    · intro u mu v mv
      obtain ⟨s,sm,mv⟩ := List.mem_flatMap.mp mv
      exact ((at_tip mu).2.trans_lt (low _ sm)).trans_le (at_tip mv).1

theorem tips_length (old : List CutGuard) : (old.flatMap tips).length≤2*old.length := by
  induction old with
  | nil => simp
  | cons guard tail ih =>
    have bound : (tips guard).length≤2 := by unfold tips;split <;> simp
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

def interiorRows (a b : ℝ) (xs : List Point) := xs.filter (fun p => decide (p.1∈Ioo a b))

/-- Eight ticks per block and six per point flatten the input. The
guard walk charges each visit, each skip and each free row. Computing
both endpoints costs 30 ticks per guard. The merge shares its tail.
The final filter reserves a new row for each copied item. -/
def build (a b : ℝ) (blocks : List Block) (next : List CutGuard) : TimeM ℕ (List Point) := do
  let xs := columns blocks
  TimeM.tick (8*blocks.length+6*xs.length+1)
  let loose := ShortcutGuardScan.scan next xs
  TimeM.tick (10*loose.cost)
  let faces := next.flatMap tips
  TimeM.tick (30*next.length+1)
  let mix := mergeStreams loose.free faces
  TimeM.tick (8*mix.2+1)
  TimeM.tick (14*mix.1.length+1)
  pure (interiorRows a b mix.1)

theorem build_spec (a b : ℝ) (fit : Fits old blocks parts) (ord : Sorted (data parts))
    (sorted : Ordered next) :
    let out := build a b blocks next
    Sorted out.ret ∧
    (∀p,p∈out.ret ↔ p.1∈Ioo a b ∧
      ((p∈columns blocks ∧ ∀g∈next,¬CutHits g p) ∨ ∃g∈next,p∈tips g)) ∧
    out.ret.length≤3*blocks.length+2*next.length ∧
    out.time≤152*blocks.length+104*next.length+14 := by
  let xs := columns blocks
  let loose := (ShortcutGuardScan.scan next xs).free
  let faces := next.flatMap tips
  let mix := mergeStreams loose faces
  have order : Sorted xs := ord.sublist fit.sublist
  obtain ⟨_,sub,_,mem⟩ := ShortcutGuardScan.spec next xs sorted (order.imp (fun h => h.le))
  have l : Sorted loose := order.sublist sub
  have f : Sorted faces := tips_sorted sorted
  obtain ⟨perm,inc,paid⟩ := mergeStreams_spec_public loose faces
    (l.imp (fun h => h.le)) (f.imp (fun h => h.le))
  have nd {ys : List Point} (h : Sorted ys) : (ys.map Prod.fst).Nodup :=
    List.pairwise_map.mpr (h.imp (fun lt => lt.ne))
  have unique : (mix.1.map Prod.fst).Nodup := by
    apply (perm.map Prod.fst).nodup_iff.mpr
    rw [List.map_append,List.nodup_append]
    refine ⟨nd l,nd f,?_⟩
    intro x hx y hy same
    subst y
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,mv,eq⟩ := List.mem_map.mp hy
    obtain ⟨g,mg,tip⟩ := List.mem_flatMap.mp mv
    exact ((mem u).mp mu).2 _ mg (show u.1∈Icc g.lo g.hi from eq ▸ at_tip tip)
  have strong : Sorted mix.1 := by
    have ne : mix.1.Pairwise (fun u v => u.1≠v.1) := List.pairwise_map.mp unique
    exact (inc.and ne).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have bx : xs.length≤3*blocks.length := fit.length
  have bl : loose.length≤xs.length := sub.length_le
  have bf : faces.length≤2*next.length := tips_length _
  have bm : mix.1.length=loose.length+faces.length := perm.length_eq.trans (List.length_append ..)
  have bound : (interiorRows a b mix.1).length≤mix.1.length := List.length_filter_le ..
  have charge := ShortcutGuardScan.cost next xs
  simp only [build,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure]
  refine ⟨strong.filter _,?_,?_,?_⟩
  · intro u
    change u∈interiorRows a b mix.1 ↔ _
    rw [interiorRows,List.mem_filter,decide_eq_true_iff,perm.mem_iff,List.mem_append,mem,List.mem_flatMap]
    exact and_comm
  · change (interiorRows a b mix.1).length≤_
    omega
  · change 8*blocks.length+6*xs.length+1+(10*(ShortcutGuardScan.scan next xs).cost+
      (30*next.length+1+(8*mix.2+1+(14*mix.1.length+1+0))))≤_
    change mix.2≤loose.length+faces.length at paid
    omega

end Tape

end CreateShortcuts

end DCH.Merger
