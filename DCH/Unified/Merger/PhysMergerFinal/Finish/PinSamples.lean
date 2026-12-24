module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinErasure
import Mathlib.Tactic

/-! All recorded addresses still belong to surviving vertices. The old pivot is excluded. -/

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

def Active (job : Work root I J K G u b flip p xs h f src out) (v : Loc) :=
  v ∈ job.x.all ∧ v ≠ job.a.pivot

theorem Saved.old (a : Saved job vs') (i : ℕ) :
    savedAt vs' targets (.ptr i) ↔ ∃ z ∈ job.rows.map Prod.snd, i = z.addr := by
  constructor
  · rintro ⟨k,mk,eq⟩
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mk
    rcases a.other.1 j mj with no|⟨z,mz,yes⟩
    · have n : Word.ptr i = Word.nil := eq.trans no.1
      contradiction
    exact ⟨_,mz,Word.ptr.inj (eq.trans yes.1)⟩
  rintro ⟨z,mz,rfl⟩
  obtain ⟨i,mi,yes⟩ := a.other.2 _ mz
  exact ⟨_,List.mem_map_of_mem mi,yes.1.symm⟩

theorem Saved.live (a : Saved job vs') {idx : Idx} (mi : idx ∈ bothSamples) :
    vs' idx = .nil ∨ ∃ v, Active job v ∧ vs' idx = .ptr v.cache := by
  obtain ⟨_,_,_,_,live,ov,_,_⟩ := job.post.indices
  have nd := (old_links live ov b).nd
  obtain ⟨pre,post,cut,west_,east_⟩ := a.first.2
  have outside : job.a.pivot ∉ pre ∧ job.a.pivot ∉ post := by
    rw [cut] at nd
    exact ⟨fun m => (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl,
      (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1⟩
  rcases List.mem_append.mp mi with early|late
  · obtain ⟨j,mj,rfl⟩ := List.mem_map.mp early
    rcases List.mem_append.mp mj with m|m
    · rcases west_.1 j m with nil|⟨v,mv,e⟩
      · exact .inl nil
      have mem := (List.mem_filter.mp (List.mem_reverse.mp mv)).1
      exact .inr ⟨_,⟨inAll (b:=b) (by rw [cut];exact List.mem_append_left _ mem),
        fun eq => outside.1 (eq ▸ mem)⟩,e⟩
    rcases east_.1 j m with nil|⟨v,mv,e⟩
    · exact .inl nil
    have mem := (List.mem_filter.mp mv).1
    exact .inr ⟨_,⟨inAll (b:=b) (by rw [cut];exact List.mem_append_right _ (.tail _ mem)),
      fun eq => outside.2 (eq ▸ mem)⟩,e⟩
  obtain ⟨i,mj,m⟩ := List.mem_flatMap.mp late
  obtain ⟨k,mk,rfl⟩ := List.mem_map.mp m
  have empty (x : Gathered (vs' ∘ eastBank) (section_ i) []) :
      vs' (eastBank (PinUndo.out k)) = .nil :=
    (x.1 k mk).resolve_right (by simp)
  rcases a.other.1 _ mj with no | ⟨z,_,yes⟩
  · obtain ⟨_,vs,got,cov⟩ := no
    change vs = [] at cov
    exact .inl (empty (cov ▸ got))
  obtain ⟨_,vs,got,cov⟩ := yes
  change Covers job.data b z vs at cov
  rw [Covers] at cov
  split at cov
  · obtain ⟨l,_,pre',raw,path,rfl⟩ := cov
    rcases got.1 k mk with nil|⟨v,mv,e⟩
    · exact .inl nil
    have mem : v ∈ job.x.lane (!b) := by
      rw [←job.post.model.other,path]
      exact List.mem_append_right _ ((List.mem_cons.mp mv).elim
        (fun e => List.mem_cons.mpr (.inl e)) (fun m => .tail _ (List.mem_filter.mp m).1))
    have diff : v ≠ job.a.pivot := by
      intro h
      have pivot := (old_links live ov b).side job.a.pivot (by simp [cut])
      have old := (old_links live ov (!b)).side v mem
      rw [h,pivot] at old
      cases b <;> contradiction
    exact .inr ⟨_,⟨inAll mem,diff⟩,e⟩
  exact .inl (empty (cov ▸ got))

theorem Saved.available (a : Saved job vs') (avail : ∀ v ∈ job.x.all, v ≠ job.a.pivot → v.cache ∈ g) :
    Available g vs' bothSamples := by
  intro i mi
  exact (a.live mi).imp_right fun ⟨v,act,e⟩ => ⟨_,avail v act.1 act.2,e⟩

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
