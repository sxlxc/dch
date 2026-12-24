module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexHeaders
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PortRecovery
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}


namespace Indexing
open SpineFront ArchivePath CutList Extract
variable {x : Data} {z : SiteData} {k g base : Heap} {tab : IncidentTable} {l r xs' : List ℕ}

private theorem word_ext {u v : Fin 10 → Word}
    (c0 : u 0 = v 0)
    (c1 : u 1 = v 1)
    (c2 : u 2 = v 2)
    (c3 : u 3 = v 3)
    (c4 : u 4 = v 4)
    (c5 : u 5 = v 5)
    (c6 : u 6 = v 6)
    (c7 : u 7 = v 7)
    (c8 : u 8 = v 8)
    (c9 : u 9 = v 9) : u = v := by
  funext i
  fin_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9

private theorem read_labels (z : SiteData) (a b l r : Word)
    (j : Fin 10) (lo : 2 ≤ j.val) (hi : j.val ≤ 6) :
    siteRow z a b l r .nil j = siteRow z .nil .nil .nil .nil .nil j := by
  fin_cases j <;> simp_all +decide [siteRow]

private theorem at_0 (z : SiteData) (a b l r : Word) :
    siteRow z a b l r .nil 0 = a := by simp [siteRow]

private theorem at_1 (z : SiteData) (a b l r : Word) :
    siteRow z a b l r .nil 1 = b := by simp [siteRow]

private theorem at_7 (z : SiteData) (a b l r : Word) :
    siteRow z a b l r .nil 7 = l := by simp [siteRow]

private theorem at_8 (z : SiteData) (a b l r : Word) :
    siteRow z a b l r .nil 8 = r := by simp [siteRow]

private theorem at_9 (z : SiteData) (a b l r : Word) :
    siteRow z a b l r .nil 9 = .nil := by simp [siteRow]

private theorem set_header {row : TieBookWrapper.Row}
    (rd : h.lookup z.addr = some row) (stop : row 9 = .nil)
    (desc : ∀ i : Fin 10, 2 ≤ i.val → i.val ≤ 6 → row i = siteRow z .nil .nil .nil .nil .nil i) :
    Reads h z := by
  let target := siteRow z (row 0) (row 1) (row 7) (row 8) .nil
  have core (i : Fin 10) (lo : 2 ≤ i.val) (hi : i.val ≤ 6) : row i = target i :=
    (desc i lo hi).trans (read_labels _ _ _ _ _ i lo hi).symm
  have eq : row = target := word_ext (at_0 ..).symm (at_1 ..).symm
    (core 2 (by decide) (by decide))
    (core 3 (by decide) (by decide))
    (core 4 (by decide) (by decide))
    (core 5 (by decide) (by decide))
    (core 6 (by decide) (by decide))
    (at_7 ..).symm (at_8 ..).symm (stop.trans (at_9 ..).symm)
  exact ⟨row 0,row 1,row 7,row 8,rd.trans (congrArg some eq)⟩

theorem Reads.original (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (m : z ∈ x.both) : Reads h z := by
  obtain ⟨p,q,rd⟩ := (Scrubbing.site_old live.graph m).1
  have pos : z.addr ∈ x.both.flatMap SiteData.ids :=
    List.mem_flatMap.mpr ⟨z,m,by simp [SiteData.ids]⟩
  have rd' := ViewPlacement.internal live.graph live.placed (.inr pos) rd
  obtain ⟨row,lk,last,cols⟩ := Crossing.ninth live.graph ov pos rd'
  obtain ⟨v,rv,same⟩ := ov.rows _ _ rd'
  obtain rfl := Option.some.inj (rv.symm.trans lk)
  have sixth : v 6 = siteRow z p q .nil .nil .nil 6 := (same 6).resolve_right fun e => by
    have bad := e.2.1
    simp [siteRow,SiteData.flags] at bad
  apply set_header lk (by simpa [siteRow] using last)
  intro i lo hi
  have e : v i = siteRow z p q .nil .nil .nil i := by
    rcases hi.eq_or_lt with e|e
    · obtain rfl : i = 6 := by omega
      exact sixth
    exact cols _ e
  rw [e]
  have cases' : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl <;> simp [siteRow]

theorem Reads.outside (o : Option ℕ) (w : Word) (j : Fin 10) (hj : j = 7 ∨ j = 8)
    (a : Reads h z) : Reads (updField h o j w) z := by
  obtain ⟨p,q,l,r,rd⟩ := a
  obtain ⟨u,lk,eq⟩ := read_update rd o j w
  apply set_header lk
  · rw [eq,ite_eq_right (by omega)]
    simp [siteRow]
  intro i lo hi
  rw [eq,ite_eq_right (by omega)]
  have cases' : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl <;> simp [siteRow]

theorem Reads.gap {l r : List ℕ} (a : Reads h z) : Reads (Extract.gap h l r) z :=
  (a.outside _ _ _ (.inr rfl)).outside _ _ _ (.inl rfl)

theorem Reads.trail {a b : Lists} (old : Reads h z) (log : Trail h a k b) : Reads k z := by
  induction log with
  | start => exact old
  | cut _ _ _ ih => exact (ih.relink _ _ _ (by simp)).relink _ _ _ (by simp)

theorem Reads.unlinked (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (m : z ∈ x.both) (log : Unlinked x root h k l xs' r) : Reads k z := by
  obtain ⟨_,tr,rfl⟩ := log.log
  obtain ⟨_,_,_,_,rd⟩ := (Reads.original live ov m).gap.trail tr
  have pos : z.addr ∈ x.both.flatMap SiteData.ids :=
    List.mem_flatMap.mpr ⟨z,m,List.mem_cons_self⟩
  have ne : z.addr ≠ root := fun e => (List.nodup_cons.mp live.graph.unique).1
    (List.mem_append_right _ (e ▸ pos))
  exact ⟨_,_,_,_,(Finmap.lookup_insert_of_ne _ ne).trans rd⟩

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
