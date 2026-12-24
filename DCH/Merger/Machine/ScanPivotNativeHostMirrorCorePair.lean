module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBuild
import Mathlib.Tactic

/-! Build both directions on one heap. True-side installation leaves every false-side binding and row live. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Creation
open BridgeCode PaperReplace PaperReplace.Direct ClippedLookup Overlay ApplyShortcuts SpliceView
open HeapFrame (Names)
open scoped Classical

variable {h k : Storage} {i : ℕ} {I : Inputs} {d : Bool} {φ : Names} {manager : Direct.Active I}
local notation "initial_" => List.toFinset (Inputs.side I d)
open BridgeCode.Capture SharedHandle.Alignment TwoSource

namespace Plan
variable {a₀ : Plan manager d} {v₁ : MarkedVertex} {g₁ : CutGuard} {k₁ : Shortcut}
local notation "cuts_" => (a₀.model.G)
local notation "board_" => (a₀.proof.slab)
local notation "path_" => (UpperChain (discretize initial_ cuts_))
local notation "side_" => (manager.source)
local notation "foot_" => (footprint (φ manager.source.root) (φ manager.source.l) (φ manager.source.r)
  (manager.source.A.map (cell φ)) (manager.source.B.map (cell φ)) (book φ side_))

variable {id : Map} {edges : Incidents} {atlas : Atlas I (relocated φ manager.source)}
local notation "pub_" => (locate (book φ side_))
local notation "atRoom_" => (fun p => roomsAt φ side_ p true)

variable {l : Plan manager false} {r : Plan manager true} {j : Storage}
  {other : Map} {t₁ t₂ : ℕ} {more : Incidents}

theorem Built.coexist (one : Built l φ id edges h j t₁) (two : Built r φ other more j k t₂)
    (port : Portal side_ φ h atlas) (dis : exclusive I) : Seated l φ k id edges := by
  have second := one.frame.portal port
  have all (p) (m : p∈I.right) :
      ∃v∈r.proof.slab.marks,v.p=p := by
    apply List.mem_map.mp
    rw [r.valid.rep.marks.geometry.points,←port.ready.legal.side_canonical true]
    exact m
  refine ⟨?_,?_,one.rows.private_⟩
  · intro z m
    have on := one.rows.rows _ m
    refine (two.off _ (Finmap.mem_of_lookup_eq_some on) ?_).trans on
    have old : z.1∈l.labels := by
      rw [←fst_layout l id edges]
      exact List.mem_map_of_mem m
    intro p mp eq
    obtain ⟨v,mv,rfl⟩ := all _ mp
    exact one.fresh _ old (eq.symm ▸ (sourceRoom port mv).2.2)
  intro v m
  have off : ∀p∈I.side true,atRoom_ v.p≠atRoom_ p := by
    intro p mp eq
    obtain ⟨w,mw,rfl⟩ := all _ mp
    have same := (port.unique _ (sourceRoom port m).1 _ (sourceRoom port mw).1 _ _ eq).1
    exact Finset.disjoint_left.mp dis (List.mem_toFinset.mpr (marked port.ready.legal m))
      (List.mem_toFinset.mpr (same.symm ▸ mp))
  unfold FingerTree.Code.read
  rw [two.off _ (sourceRoom second m).2.2 off]
  exact one.rows.reference _ m

def emptyEdges : Incidents := fun _ _ => .nil

structure Pair (l : Plan manager false) (r : Plan manager true) (φ : Names) (h k : Storage) (cost : ℕ) where
  mid : Storage
  left : Map
  right : Map
  lt : ℕ
  rt : ℕ
  first : Install l φ left emptyEdges h mid lt
  second : Install r φ right emptyEdges mid k rt
  charge : cost=lt+rt

theorem pair_runs (l : Plan manager false) (r : Plan manager true) (ok : manager.Valid)
    (port : Portal side_ φ h atlas) :
    ∃k t,Nonempty (Pair l r φ h k t) := by
  obtain ⟨i,j,t,⟨f⟩,res⟩ := l.install ok port emptyEdges
  obtain ⟨n,k,u,⟨s⟩,_⟩ := r.install ok (res.frame.portal port) emptyEdges
  exact ⟨k,t+u,⟨⟨j,i,n,t,u,f,s,rfl⟩⟩⟩

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
