module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinSamples
import Mathlib.Tactic

/-! The erasure only changes cache port eight on surviving vertices of the old graph. -/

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

def Complete (job : Work root I J K G u b flip p xs h f src out) (reg : View) :=
  ∀ v ∈ job.x.all, v ≠ job.a.pivot → ∀ row, h.lookup v.cache = some row →
    ∀ z ∈ job.rows.map Prod.snd, row 8 = .ptr z.addr → savedAt reg bothSamples (.ptr v.cache)

def Original (job : Work root I J K G u b flip p xs h f src out) (g : Heap) :=
  ∀ v ∈ job.x.all, v ≠ job.a.pivot → ∀ row, g.lookup v.cache = some row → row 8 = .nil ∨
    ∃ old, h.lookup v.cache = some old ∧ old 8 = row 8

structure Erased (job : Work root I J K G u b flip p xs h f src out) (before g : Heap) : Prop where
  keys : g.keys = before.keys
  keep : ∀ i r, before.lookup i = some r → ∃ q, g.lookup i = some q ∧
    (q = r ∨ q 8 = .nil ∧ (∃ z ∈ job.rows.map Prod.snd, r 8 = .ptr z.addr) ∧
      ∀ j, j ≠ 8 → q j = r j)
  off : ∀ i, (∀ v ∈ job.x.all, v ≠ job.a.pivot → i ≠ v.cache) →
    g.lookup i = before.lookup i
  clear : ∀ v ∈ job.x.all, v ≠ job.a.pivot → ∀ z ∈ job.rows.map Prod.snd,
    ∀ row, g.lookup v.cache = some row → row 8 ≠ .ptr z.addr

theorem Saved.erases (a : Saved job vs') (filled : Complete job vs') (before' : Original job before)
    (rp : Replay vs' bothSamples targets before g) : Erased job before g := by
  refine ⟨rp.keys,?_,?_,?_⟩
  · intro i r lk
    refine ⟨_,rp.rows _ _ lk,?_⟩
    rw [eraseAt]
    split
    · rename_i hit
      rcases hit.2 with ⟨k,mk,ptr⟩
      obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mk
      rcases a.other.1 _ mj with no | ⟨z,mz,yes⟩
      · left
        have nil : r 8 = .nil := ptr.trans no.1
        rw [←nil,Function.update_eq_self]
      exact .inr ⟨Function.update_self ..,⟨z,mz,ptr.trans yes.1⟩,
        fun _ ne => Function.update_of_ne ne ..⟩
    exact .inl rfl
  · intro i off
    cases lk : before.lookup i with
    | none =>
      exact Finmap.lookup_eq_none.mpr (by
        rw [←Finmap.mem_keys,rp.keys,Finmap.mem_keys]; exact Finmap.lookup_eq_none.mp lk)
    | some row =>
      rw [rp.rows _ _ lk,eraseAt]
      apply congrArg some
      apply ite_eq_right
      rintro ⟨⟨idx,mi,e⟩,_⟩
      rcases a.live mi with no|⟨v,u,ptr⟩
      · exact Word.noConfusion (e.trans no)
      exact off _ u.1 u.2 (Word.ptr.inj (e.trans ptr))
  intro v mv ne z mz q lk eq
  have mem := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  rw [rp.keys,Finmap.mem_keys] at mem
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp mem
  cases Option.some.inj (lk.symm.trans (rp.rows _ _ rd))
  rw [eraseAt] at eq
  split at eq
  · simp at eq
  rename_i miss
  obtain no|⟨old,prev,same⟩ := before' v mv ne r rd
  · exact Word.noConfusion (no.symm.trans eq)
  exact miss ⟨filled v mv ne old prev z mz (same.trans eq),by rw [eq];exact (a.old _).mpr ⟨_,mz,rfl⟩⟩

theorem erase_of_complete (a : Saved job m.reg) (filled : Complete job m.reg)
    (avail : ∀ v ∈ job.x.all, v ≠ job.a.pivot → v.cache ∈ m.heap)
    (orig : Original job m.heap) :
    ∃ n, erase.Runs m n eraseCost m.size ∧ Erased job m.heap n.heap := by
  obtain ⟨n,go,rp⟩ := erase_replay (a.available avail)
  exact ⟨_,go,a.erases filled orig rp⟩

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
