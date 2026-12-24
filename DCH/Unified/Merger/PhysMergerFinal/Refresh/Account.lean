module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Processed
import Mathlib.Tactic

/-! The surviving site is charged for at most two physical repairs. Full
retirement is charged once, including its two boundary columns. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SplitterFast (fastSplitter)
open Launch (oldInner oldOuter edited family End Scanned)
open CutList
open CertRefine.Seed (Contains)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z y : SiteData}
  {back : Bool} {s v : State} {τ : Params} {i : Fin 24} {n k : ℕ}
  {pre post : List SiteData}


open Historical
variable {a : Enclosed w t} {x : SiteData} {r : State} {m j : ℕ}

theorem Processed.removed (frame : Active a s pre z post) (mem : z ∈ stream false w.hist)
    (lost : Retire.Lost w z back n) (gone : Retire.Indexed s v pre z post) :
    Processed a pre z post s v (Retire.rate*(1+z.inner.length)+48+1+32) none := by
  refine ⟨by simpa using frame.remove gone,by simpa using gone.head,
    Preserved.retired gone frame.nd,?_,?heap,.retired lost,by simp,by simp⟩
  case heap =>
    rw [gone.keys]
    ext i
    simp only [Option.toList_none,List.append_nil,Finset.mem_sdiff,List.mem_toFinset,
      List.flatMap_append,List.flatMap_cons,List.mem_append]
    tauto
  filter_upwards [w.ordered,lost] with τ data cert
  obtain ⟨_,_,_,_,_,_,order,_⟩ := data
  obtain ⟨i,j,_,_,_,lo,hi,_⟩ := order.stationary_band mem
  intro old new csp
  have le : intervalWeight (oldInner w τ)
      (phaseDrop (oldInner w τ) (oldOuter w τ) (edited w τ) old new csp)
      i.point.1 j.point.1 ≤ Launch.drop w τ old new csp := by
    apply Finset.sum_le_sum
    intro x _
    split <;> simp
  have len := ((cert i j lo hi).length old new csp).trans (Nat.add_le_add_right le 2)
  have cost := Nat.mul_le_mul_left Retire.rate
    (show 1+z.inner.length ≤ 3*(1+xs.length+Launch.drop w τ old new csp) by omega)
  rw [←Nat.mul_assoc] at cost
  have reserve : archiveReserve (pre ++ Option.toList (none : Option SiteData) ++ post) ≤
      archiveReserve (pre ++ z::post) := by simp [archiveReserve]
  rw [processRate,retireLimit,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

private theorem finished (done : Fate w z (some y)) (ptr : y.addr = z.addr)
    (head : bankRegs v 16 = front ((pre ++ z::post).map SiteData.addr))
    (work : Working w v.heap (pre ++ y::post))
    (keep : Preserved s.heap v.heap (pre ++ z::post) z)
    (src : StampedPayload w.x (!b) v.heap y (.ptr a.left.addr) (.ptr a.right.addr))
    (sub : y.inner.Sublist z.inner)
    (keys : z.keys = Candidate.keys z.inner → y.keys = Candidate.keys y.inner)
    (rest : v.heap.keys \ ((pre ++ y::post).flatMap SiteData.ids).toFinset =
      s.heap.keys \ ((pre ++ z::post).flatMap SiteData.ids).toFinset)
    (cost : k + archiveReserve (pre ++ y::post) ≤ archiveReserve (pre ++ z::post) + (2*hitFee+32)) :
    Processed a pre z post s v k (some y) := by
  refine ⟨by simpa using work,?_,keep,?_,by simpa using rest,done,?_,?_⟩
  · simpa [ptr] using head
  · filter_upwards with τ
    intro old new csp
    have le := Nat.le_mul_of_pos_right processRate
      (show 0 < 1 + xs.length + Launch.drop w τ old new csp by omega)
    simp only [Option.toList_some,List.append_assoc,List.singleton_append]
    unfold processRate at *
    omega
  · intro q hit
    obtain rfl := Option.mem_some_iff.mp hit
    exact src
  intro q hit
  obtain rfl := Option.mem_some_iff.mp hit
  exact ⟨ptr,sub,keys⟩

theorem Processed.one (frame : Active a s pre z post)
    (head : bankRegs s 24 = front ((pre ++ z::post).map SiteData.addr))
    (near : w.Decides z back .nil) (far : Clear w z (!back))
    (step : RepairedIn a pre z y post back s v n k) :
    Processed a pre z post s (restoredHead v) (k+32) (some y) := by
  have save := step.bank 24 (by decide) (by decide)
  have bill := step.queue.2.2
  obtain ⟨mid,_,_,_,l,q,change,colors,_,_,eq,_⟩ := step.stage
  exact finished (.single near far step.installed ⟨mid,l,q,colors,change.length,eq⟩) step.addr
    ((restore_head v).trans (save.trans head)) (step.working frame.toWorking)
    (Preserved.replaced frame.nd step.away) step.payload step.sublist step.canonical step.rest (by omega)

theorem Processed.two (frame : Active a s pre z post)
    (head : bankRegs s 24 = front ((pre ++ z::post).map SiteData.addr))
    (lo : w.Decides z false .nil) (hi : w.Decides z true .nil)
    (one : RepairedIn a pre z y post false s v n k)
    (two : RepairedSecond a pre z y x post v (switched v) r n m j) :
    Processed a pre z post s (restoredHead r) (k+j+32) (some x) := by
  have first := one.bank 24 (by decide) (by decide)
  have second := two.bank 24 (by decide) (by decide)
  have mid : bankRegs (switched v) 24 = bankRegs v 24 := (switch_more v).2.2.2.1
  have work : Working w (switched v).heap (pre ++ y::post) := one.working frame.toWorking
  have keep : Preserved s.heap r.heap (pre ++ z::post) z := by
    apply Preserved.replaced frame.nd
    intro l off row rd
    exact two.away _ (one.unrelated (Finmap.mem_of_lookup_eq_some rd) off) _ (one.away l off row rd)
  have low := one.queue.2.2
  have high := two.queue.2.2
  exact finished (.both lo hi two.installed) (two.addr.trans one.addr)
    ((restore_head r).trans (second.trans (mid.trans (first.trans head)))) (two.working work)
    keep two.payload (two.sublist.trans one.sublist) (fun h => two.canonical (one.canonical h))
    (two.rest.trans one.rest) (by omega)

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
