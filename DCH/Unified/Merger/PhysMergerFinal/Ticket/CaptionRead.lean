module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Caption
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Wire
import Mathlib.Tactic

/-! Read the old transition pointers and both endpoint locators before any owner is released. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Reverse (Entry Sheet Links Fits EventAt)
open Launch (oldInner edited family)
open CertRefine.Seed (Contains)
open GuardWindowBridge Schedule DisjointCoreBack
open FingerTree24Mut (Step)
open Contact (firstNode lastNode far separator divider)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g g' : Heap} {east : Bool} {s t v : State}
  {es ys : List Entry} {en : Entry} {events old news : List Event} {item : Event}
  {q : Exact.Query} {j : BandJob} {z : BoundRec}
  {bands : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {e : EventAt w τ}

open Set
open PhysMergerFinal.Finish
open DisjointCoreCreate.Bridge (Consecutive)
variable {o t₀ : OwnerRec} {l r : Loc} {A B : Inputs}

open SpineFront SpineCore ArchivePath Extract
open Cost (Recorded Words Encodes)
variable {j : Fin 6} {args : Fin 64 → Word} {tab : IncidentTable}

variable {m m' : Store 64 10} {v₀ : Loc}

theorem source_read (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (mv : v₀ ∈ x.all) : ∃ row, h.lookup v₀.node = some row ∧ row 7 = .ptr v₀.addr := by
  have m := List.mem_of_getElem? (locate_node live.graph mv).choose_spec.2.1
  obtain ⟨_,read,tag⟩ := lane_node (live.graph.lanes v₀.side).tagged m
  exact ⟨_,node_read live ov mv (ViewPlacement.internal live.graph live.placed
    (.inl (List.mem_map_of_mem mv)) read),tag⟩

def ptrSlot (j : Fin 6) := Fin.castAdd 32 (Cost.slot j 3)

def readExtra (j : Fin 6) : Step 64 10 :=
  .ifEq (ptrSlot j) 4 .skip (.seqList [
    .read (ptrSlot j) 6 (caption j 2), .read (ptrSlot j) 7 (caption j 3),
    .read (ptrSlot j) 2 (caption j 0), .read (ptrSlot j) 3 (caption j 1),
    .read (caption j 0) 7 (caption j 0), .read (caption j 1) 7 (caption j 1)])

theorem readExtra_exec (live : ViewGraph w.x root base g tab) (ov : SpineOverlay w.x g h)
    (sp : Split m.heap h f) (zero : m.reg 4 = .nil)
    (mem : o ∈ DisjointCoreFront.owners w.x) (ptr : m.reg (ptrSlot j) = .ptr o.addr) :
    ∃ t, (readExtra j).exec m = some t ∧ t.heap = m.heap ∧ Caption w t.reg j o ∧
      ∀ i, (∀ k, i ≠ caption j k) → t.reg i = m.reg i := by
  obtain ⟨_,_,a,b⟩ := Placement.ownerEnds live.graph _ mem
  obtain ⟨_,la,ha⟩ := source_read live ov a
  obtain ⟨_,lb,hb⟩ := source_read live ov b
  obtain ⟨z,mz,own⟩ := List.mem_filterMap.mp mem
  obtain ⟨_,old,_⟩ := owner_access live.graph mz own
  have rd := ViewPlacement.internal live.graph live.placed
    (.inr (List.mem_flatMap.mpr ⟨z,mz,by simp [SiteData.ids,own]⟩)) old
  obtain ⟨row,lk,e⟩ := ov.read rd
  let t := (((((m.put (caption j 2) (row 6)).put (caption j 3) (row 7)).put
    (caption j 0) (.ptr o.leftSrc.node)).put (caption j 1) (.ptr o.rightSrc.node)).put
    (caption j 0) (.ptr o.leftSrc.addr)).put (caption j 1) (.ptr o.rightSrc.addr)
  have inj : Function.Injective (caption j) := by
    intro i k h;apply Fin.ext;have eq := congrArg Fin.val h;change 32+(8+4*j.val+i.val) = 32+(8+4*j.val+k.val) at eq;omega
  have sep (i) : ptrSlot j ≠ caption j i := by
    intro h;have eq := congrArg Fin.val h;change 8+4*j.val+3 = 32+(8+4*j.val+i.val) at eq;omega
  refine ⟨t,Step.exec_ifEq_false (by rw [zero,ptr];simp) ?_,rfl,⟨?_,?_,_,lk,?_,?_⟩,?_⟩
  · simp +decide [Step.seqList,Step.exec,Store.put,t,inj.eq_iff,sep,ptr,sp.read lk,
      e 2 (by decide),e 3 (by decide),ownerRow,sp.read la,sp.read lb,ha,hb]
  all_goals simp +decide [t,Store.put,inj.eq_iff]
  intro i n
  simp [n]

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
