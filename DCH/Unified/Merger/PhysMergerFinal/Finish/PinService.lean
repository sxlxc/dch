module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinSurvivors
import Mathlib.Tactic

/-! Cache cleanup has one fixed output on its owned heap for every possible disjoint frame. -/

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

open Overlay Historical PhysMergerStep
open CertRefine.Seed (Contains)
open DisjointCoreBack.Hull
open Start.Probe (TableWidth TableMem)
open TwoPhaseEngine.FrontWire (Source Load)
namespace PinUndo
variable {d : Bool} {z : SiteData} {τ : Params}

open TieBookWrapper (Row)
variable {m : Reader} {vs' : View} {v : Loc} {g before : Heap}
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000


variable {row : Row} {i : ℕ} {more full final : Heap}

theorem Cleaned.same (a : Cleaned job before g) (i : ℕ) (r : Row)
    (lk : g.lookup i = some r) :
    ∃ old, before.lookup i = some old ∧ ∀ j : Fin 10, j ≠ 8 → old j = r j := by
  have m := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  rw [a.domain,Finmap.mem_keys] at m
  obtain ⟨old,rd⟩ := Finmap.mem_iff.mp m
  have exists_ : ∃ q, (demote job before).lookup i = some q ∧ ∀ j : Fin 10, j ≠ 8 → old j = q j := by
    rw [demote]
    split
    · by_cases e : i = job.a.pivot.cache
      · subst i
        exact ⟨_,updField_lookup_self _ _ rd,fun _ n => (Function.update_of_ne n ..).symm⟩
      rw [updField_lookup_ne _ _ (by simp [Ne.symm e])]
      exact ⟨_,rd,fun _ _ => rfl⟩
    exact ⟨_,rd,fun _ _ => rfl⟩
  obtain ⟨q,seen,back⟩ := exists_
  obtain ⟨_,hit,pres⟩ := a.keep _ _ seen
  cases Option.some.inj (lk.symm.trans hit)
  refine ⟨_,rd,?_⟩
  rcases pres with same|⟨_,_,p⟩
  · rw [same];exact back
  exact fun j n => (back j n).trans (p _ n).symm

theorem Replay.frame (piece : Replay vs' bothSamples targets before g)
    (whole : Replay vs' bothSamples targets full final) (sp : Split full before more)
    (avail : Available before vs' bothSamples) : Split final g more := by
  refine ⟨?_,TieBookWrapper.sepKeys piece.keys sp.sep⟩
  apply Finmap.ext_lookup
  intro i
  by_cases m : i ∈ before
  · obtain ⟨_,lk⟩ := Finmap.mem_iff.mp m
    exact (whole.rows _ _ (sp.read lk)).trans (TieBookWrapper.leftRead (piece.rows _ _ lk)).symm
  have off : i ∉ g := by rwa [←Finmap.mem_keys,piece.keys,Finmap.mem_keys]
  rw [Finmap.lookup_union_right off]
  have orig : full.lookup i = more.lookup i := by rw [sp.eq,Finmap.lookup_union_right m]
  cases rd : more.lookup i with
  | none =>
    exact Finmap.lookup_eq_none.mpr (by
      rw [←Finmap.mem_keys,whole.keys,Finmap.mem_keys]
      exact Finmap.lookup_eq_none.mp (orig.trans rd))
  | some row =>
    rw [whole.rows _ _ (orig.trans rd),eraseAt]
    apply congrArg some
    apply ite_eq_right
    rintro ⟨⟨k,mk,e⟩,_⟩
    rcases avail _ mk with nil|⟨j,mj,p⟩
    · exact Word.noConfusion (e.trans nil)
    exact m ((Word.ptr.inj (e.trans p)).symm ▸ mj)

theorem service (a : Saved job vs') (edit : PerturbedEdit I K b p xs J G flip)
    (avail : ∀ v ∈ job.x.all, (v ≠ job.a.pivot ∨ flip = true) → v.cache ∈ before)
    (orig : Original job before) :
    ∃ g, Cleaned job before g ∧ ∀ {u b}, Split u before b →
      ∃ t, (clean flip).Runs ⟨vs',u⟩ t 167111 u.keys.card ∧ Split t.heap g b := by
  obtain ⟨_,_,one⟩ := clean_precise (m:=⟨vs',before⟩) a avail
  refine ⟨_,⟨a.erases (a.complete edit) orig.demote one⟩,?_⟩
  intro full extra sp
  have live : ∀ v ∈ job.x.all, (v ≠ job.a.pivot ∨ flip = true) → v.cache ∈ full := by
    intro v mv e
    rw [sp.eq];exact Finmap.mem_union.mpr (.inl (avail _ mv e))
  obtain ⟨_,go,two⟩ := clean_precise (m:=⟨vs',full⟩) a live
  refine ⟨_,go,one.frame two ?_ ?_⟩
  · change Split (demote job full) (demote job before) extra
    rw [demote,demote]
    split
    · apply sp.poke
      rintro _ ⟨⟩
      obtain ⟨_,_,span,_⟩ := job.post.model.span
      exact avail _ (inAll (b:=b) (by simp [span])) (.inr (by assumption))
    exact sp
  apply a.available
  intro v mv ne
  change v.cache ∈ demote job before
  rw [←Finmap.mem_keys,demote_keys,Finmap.mem_keys]
  exact avail _ mv (.inl ne)

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
