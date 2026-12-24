module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Program
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.SecondHit
import Mathlib.Tactic

/-! The result of processing one site records the physical queue and the
geometry needed to recover each of its ordinary and reversed pieces. -/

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


def Clear (w : Work root I J K G u b flip p xs h f src out) (z : SiteData) (back : Bool) :=
  ∃ flag, flag ≠ Word.nil ∧ w.Decides z back flag

inductive Fate (w : Work root I J K G u b flip p xs h f src out) (z : SiteData) :
    Option SiteData → Prop
  | same (lo : Clear w z false) (hi : Clear w z true) : Fate w z (some z)
  | retired {back : Bool} {n : ℕ} (lost : Retire.Lost w z back n) : Fate w z none
  | single {y : SiteData} {back : Bool} {s : State} {n : ℕ} (near : w.Decides z back .nil) (far : Clear w z (!back))
      (done : Installed w z y back s n)
      (proof : ∃ mid l q, Trim.Colors z mid back ∧ mid.keys.length = mid.inner.length ∧
        y = update mid back l q) : Fate w z (some y)
  | both {y x : SiteData} {s v : State} {n m : ℕ} (lo : w.Decides z false .nil) (hi : w.Decides z true .nil)
      (done : InstalledBoth w z y x s v n m) : Fate w z (some x)

def processRate := retireLimit + 2*hitFee + 32

structure Processed (a : Enclosed w t) (pre : List SiteData) (z : SiteData) (post : List SiteData)
    (s v : State) (k : ℕ) (next : Option SiteData) : Prop where
  working : Working w v.heap (pre ++ next.toList ++ post)
  head : bankRegs v 16 = front ((pre ++ next.toList ++ post).map SiteData.addr)
  others : Preserved s.heap v.heap (pre ++ z::post) z
  paid : ∀ᶠ τ in levels, ∀ old new csp, k + archiveReserve (pre ++ next.toList ++ post) ≤
    archiveReserve (pre ++ z::post) + processRate * (1 + xs.length + Launch.drop w τ old new csp)
  domain : v.heap.keys \ ((pre ++ next.toList ++ post).flatMap SiteData.ids).toFinset =
    s.heap.keys \ ((pre ++ z::post).flatMap SiteData.ids).toFinset
  fate : Fate w z next
  payload : ∀ y ∈ next, StampedPayload w.x (!b) v.heap y (.ptr a.left.addr) (.ptr a.right.addr)
  same : ∀ y ∈ next, y.addr = z.addr ∧ y.inner.Sublist z.inner ∧
    (z.keys = Candidate.keys z.inner → y.keys = Candidate.keys y.inner)

variable {a : Enclosed w t} {next : Option SiteData} {m : ℕ}

theorem Processed.mono (ok : Processed a pre z post s v k next) (le : m ≤ k) :
    Processed a pre z post s v m next := by
  refine {ok with paid := ?_}
  filter_upwards [ok.paid] with τ fee
  exact fun old new csp => (Nat.add_le_add_right le _).trans (fee old new csp)

theorem Processed.move {r : State} (ok : Processed a pre z post s v k next)
    (hp : r.heap = s.heap) : Processed a pre z post r v k next :=
  {ok with others := hp.symm ▸ ok.others,domain := by rw [hp];exact ok.domain}

theorem RepairFrame.unrelated (step : RepairFrame a pre z y post back s v k)
    {j : ℕ} (present : j ∈ s.heap) (outside : j ∉ z.ids) : j ∉ y.ids := by
  obtain ⟨mid,x,g,_,_,q,change,_,_,live,rfl,_⟩ := step.stage
  rw [live.ids q,show mid.ids = Trim.fixed mid ++ mid.storage.keys.toList by rfl,
    show Trim.fixed mid = Trim.fixed z by simp [Trim.fixed,change.addr,change.lo,change.hi,change.owner]]
  intro mem
  rcases List.mem_append.mp mem with fixed|storage
  · exact outside (List.mem_append_left _ fixed)
  obtain ⟨_,_,part,_⟩ := change.after_
  have off : j ∉ z.storage :=
    fun m => outside (List.mem_append_right _ (Finset.mem_toList.mpr (Finmap.mem_keys.mpr m)))
  rw [change.before.eq] at present
  exact part.sep _ (Finmap.mem_keys.mp (Finset.mem_toList.mp storage))
    (Finmap.mem_insert.mpr (.inr ((Finmap.mem_union.mp present).resolve_left off)))

theorem Processed.kept (frame : Active a s pre z post)
    (head : bankRegs s 16 = front ((pre ++ z::post).map SiteData.addr))
    (lo : Clear w z false) (hi : Clear w z true) :
    Processed a pre z post s s 32 (some z) := by
  refine ⟨by simpa using frame.toWorking,by simpa using head,.same ..,?_,by simp,.same lo hi,?_,?_⟩
  · filter_upwards with τ
    intro old new csp
    have := Nat.le_mul_of_pos_right processRate
      (show 0 < 1 + xs.length + Launch.drop w τ old new csp by omega)
    simp only [Option.toList_some,List.append_assoc,List.singleton_append]
    unfold processRate at *
    omega
  · intro y hit
    obtain rfl := Option.mem_some_iff.mp hit
    exact frame.src
  intro y hit
  obtain rfl := Option.mem_some_iff.mp hit
  exact ⟨rfl,List.Sublist.refl _,id⟩

theorem Processed.outside (ok : Processed a pre z post s v k next)
    (j : ℕ) (live : j ∈ s.heap) (off : j ∉ (pre ++ z::post).flatMap SiteData.ids) :
    j ∉ (pre ++ next.toList ++ post).flatMap SiteData.ids := by
  have mem := Finset.mem_sdiff.mpr ⟨Finmap.mem_keys.mpr live,mt List.mem_toFinset.mp off⟩
  rw [←ok.domain] at mem
  exact mt List.mem_toFinset.mpr (Finset.mem_sdiff.mp mem).2

theorem RepairFrame.rest (step : RepairFrame a pre z y post back s v k) :
    v.heap.keys \ ((pre ++ y::post).flatMap SiteData.ids).toFinset =
      s.heap.keys \ ((pre ++ z::post).flatMap SiteData.ids).toFinset := by
  have fixed : y.ids = Trim.fixed z ++ y.storage.keys.toList := by
    obtain ⟨mid,_,_,_,_,q,change,_,_,live,rfl,_⟩ := step.stage
    rw [live.ids q,show mid.ids = Trim.fixed mid ++ mid.storage.keys.toList by rfl,
      show Trim.fixed mid = Trim.fixed z by simp [Trim.fixed,change.addr,change.lo,change.hi,change.owner]]
    cases back <;> rfl
  ext j
  simp only [Finset.mem_sdiff,List.mem_toFinset,List.flatMap_append,List.flatMap_cons,
    List.mem_append,Finmap.mem_keys]
  constructor
  · rintro ⟨m,h⟩
    rw [fixed,List.mem_append,Finset.mem_toList] at h
    rw [←Finmap.mem_keys,step.domain,Finset.mem_union,Finset.mem_sdiff,Finmap.mem_keys] at m
    rw [show z.ids = Trim.fixed z ++ z.storage.keys.toList by rfl,List.mem_append,Finset.mem_toList]
    tauto
  rintro ⟨m,h⟩
  have off : j ∉ z.ids := fun hit => h (.inr (.inl hit))
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp m
  have sep := step.unrelated m off
  exact ⟨Finmap.mem_of_lookup_eq_some (step.away _ off _ rd),by tauto⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
