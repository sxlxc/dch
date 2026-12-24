module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Preserved
import Mathlib.Tactic

/-! Charge arbitrary removals to the drop in stationary potential. The
constant includes the indexed traversal to repair the queue. -/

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

def Debited (w : Work root I J K G u b flip p xs h f src out) (k limit : ℕ) (next : List SiteData) :=
  ∀ᶠ τ in levels, ∀ old new csp, k + archiveReserve next ≤
    archiveReserve w.sites + limit * (1 + xs.length + Launch.drop w τ old new csp)

theorem Debited.mono {a d : ℕ} {next : List SiteData} (ok : Debited w k a next)
    (limit : a ≤ d) : Debited w k d next := by
  filter_upwards [ok] with τ bound
  exact fun old new csp => (bound old new csp).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ limit) _)

theorem Debited.add {a d : ℕ} {next : List SiteData} (ok : Debited w k a next)
    (initial : Launch.Paid w n d) : Debited w (n+1+k) (d+1+a) next := by
  filter_upwards [ok,initial] with τ bound start
  intro old new csp
  have := bound old new csp
  have := start old new csp
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  omega

theorem debited_const {m : ℕ} {next : List SiteData}
    (base : k + archiveReserve next ≤ archiveReserve w.sites + m) : Debited w k m next := by
  filter_upwards with τ
  exact fun old new csp =>
    base.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _)

theorem slot_index (at_ : w.sites[i.val]? = some z) (queue : w.sites = pre ++ z::post) :
    pre.length = i.val := by
  have also : w.sites[pre.length]? = some z := by
    rw [queue,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  obtain ⟨_,h⟩ := List.getElem?_eq_some_iff.mp also
  obtain ⟨_,e⟩ := List.getElem?_eq_some_iff.mp at_
  exact (Launch.unique_sites w).getElem_inj_iff.mp (h.trans e.symm)

def retireLimit := Retire.rate*3 + 49

private theorem removed_cost {m d a r u v : ℕ} (len : m ≤ d + 2)
    (reserve : u ≤ v) :
    r * (1+m) + 48 + 1 + u ≤ v + (r*3 + 49)*(1+a+d) := by
  have le : 1+m ≤ 3 * (1+a+d) := by omega
  have pay := Nat.mul_le_mul_left r le
  rw [←Nat.mul_assoc] at pay
  rw [Nat.add_mul _ 49]
  omega

theorem debit_retire (mem : z ∈ stream false w.hist) (queue : w.sites = pre ++ z::post)
    (gone : Retire.Lost w z back n) :
    Debited w (Retire.rate*(1+z.inner.length) + 48 + 1) retireLimit (pre ++ post) := by
  filter_upwards [w.ordered,gone] with τ ctx ready
  obtain ⟨_,_,_,_,_,_,order,_⟩ := ctx
  obtain ⟨i,j,_,_,_,lo,hi,_⟩ := order.stationary_band mem
  intro old new csp
  have le : intervalWeight (oldInner w τ)
      (phaseDrop (oldInner w τ) (oldOuter w τ) (edited w τ) old new csp)
      i.point.1 j.point.1 ≤ Launch.drop w τ old new csp := by
    apply Finset.sum_le_sum
    intro x _
    split <;> simp
  have len := ((ready i j lo hi).length old new csp).trans (Nat.add_le_add_right le 2)
  apply removed_cost (a:=xs.length) len
  simp [queue,archiveReserve]

theorem remove_runs (a : Enclosed w t) (mem : z ∈ stream false w.hist)
    (hp : s.heap = t.heap) (cur : bankRegs s 0 = .ptr z.addr)
    (head : bankRegs s 16 = front w.addresses) (at_ : w.sites[i.val]? = some z) :
    ∃ v pre post, (Retire.atIndex (!b) i).Runs s v (Retire.rate*(1+z.inner.length) + 48) s.size ∧
      w.sites = pre ++ z :: post ∧ pre.length = i.val ∧ Retire.Indexed s v pre z post := by
  obtain ⟨pre,post,queue⟩ := List.append_of_mem (List.mem_of_getElem? at_)
  have nd : (w.sites.flatMap SiteData.ids).Nodup := w.unique
  have src := a.stationary mem
  have work := a.writes.queue
  rw [Work.addresses,queue] at head
  rw [queue] at nd work
  rw [←hp] at work src
  have index := slot_index at_ queue
  obtain ⟨v,run,_,ok⟩ := Retire.atIndex_runs cur head src work nd index
  exact ⟨v,pre,post,run,queue,index,ok⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
