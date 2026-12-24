module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreHook
import Mathlib.Tactic

/-! The filled private table retains every incoming source handle, including the pointer to its bridge room. -/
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

variable {t t₁ t₂ t₃ : ℕ} {u j : Storage}

local notation "srcPoints_" => (List.map Cell.point (manager.source.A.map (cell φ)++manager.source.B.map (cell φ)))

theorem sourceRoom (port : Portal side_ φ h atlas) (m : v₁∈a₀.proof.slab.marks) :
    v₁.p∈srcPoints_ ∧ read h (pub_ v₁.p) 7=some (.ptr (atRoom_ v₁.p)) ∧ atRoom_ v₁.p∈h.keys := by
  have there := marked port.ready.legal m
  refine ⟨?_,rootFor port _ there,?_⟩
  · rw [List.map_append,port.ready.left,port.ready.right]
    cases d
    · exact List.mem_append_left _ there
    exact List.mem_append_right _ there
  have points : (relocated φ side_ d).map Cell.point=I.side d := by
    cases d
    · exact port.ready.left
    exact port.ready.right
  rw [←points] at there
  obtain ⟨q,mem,eq⟩ := List.mem_map.mp there
  exact eq ▸ Retained.read_live (port.mixed.slots d q mem).second

structure Written (a : Plan manager d) (id : Map) (edges : Incidents) (h k : Storage) : Prop
    extends Reserved h id a.labels k where
  loaded : Loaded k id (a.layout id edges)

theorem written (s : Stock h id a₀.labels j t₁) (f : Fill j id (a₀.layout id edges) k t₂) :
    Written a₀ id edges h k := by
  have r := s.spec
  constructor
  · constructor
    · intro i mem
      refine (f.unchanged ?_).trans (r.old _ mem)
      rw [fst_layout]
      exact fun y my eq => r.away _ my (eq ▸ mem)
    · rw [f.keys]; exact r.keep
    · rw [f.keys]; exact r.live
    · exact r.away
    · exact r.inj
    rw [f.keys,r.size]
  apply f.loaded <;> rw [fst_layout]
  · exact a₀.labels_nodup
  exact r.inj

theorem Written.where_ (w : Written a₀ id edges h k) (port : Portal side_ φ h atlas)
    (v : MarkedVertex) (m : v∈a₀.proof.slab.marks) :
    read k (pub_ v.p) 7=some (.ptr (atRoom_ v.p)) ∧ atRoom_ v.p∈k.keys := by
  obtain ⟨_,addr,live⟩ := sourceRoom port m
  refine ⟨?_,w.keep live⟩
  unfold FingerTree.Code.read
  rw [w.old _ (Retained.read_live addr)]
  exact addr

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
