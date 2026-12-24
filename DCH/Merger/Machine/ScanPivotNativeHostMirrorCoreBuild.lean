module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreInstall
import Mathlib.Tactic

/-! The installation runs on every represented source side and returns all rows, frame and space guarantees for the same execution. -/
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

variable {t : ℕ}

structure Built (a : Plan manager d) (φ : Names) (id : Map) (edges : Incidents)
    (h k : Storage) (cost : ℕ) : Prop where
  rows : Seated a φ k id edges
  frame : Stamped manager.source φ h k
  keep : h.keys⊆k.keys
  fresh : ∀x∈a.labels,id x∉h.keys
  inj : ∀x∈a.labels,∀y∈a.labels,id x=id y → x=y
  off : ∀i∈h.keys,(∀p∈I.side d,i≠roomsAt φ manager.source p true) → k.lookup i=h.lookup i
  size : k.keys.card=h.keys.card+a.labels.length
  space : k.keys.card≤h.keys.card+9*(I.side d).length
  time : cost≤771*(I.side d).length+47

theorem Install.correct (run : Install a₀ φ id edges h k t) (ok : manager.Valid)
    (port : Portal side_ φ h atlas) : Built a₀ φ id edges h k t := by
  obtain ⟨j,u,c₁,c₂,c₃,s,f,b,rfl⟩ := run
  rw [a₀.orders_eq ok] at s
  rw [a₀.emitted id edges ok] at f
  rw [a₀.live_marks id edges ok] at b
  have w := written s f
  have size : k.keys.card=h.keys.card+a₀.labels.length := by rw [b.keys,w.size]
  obtain ⟨bound,ml⟩ := a₀.labels_bound ok
  refine ⟨w.seated port b,w.stamped port b,?_,w.away,w.inj,?_,size,by omega,?_⟩
  · rw [b.keys];exact w.keep
  · intro i mem ne
    exact (b.outside (fun v m => ne _ (marked port.ready.legal m))).trans (w.old _ mem)
  have len := congrArg List.length (a₀.fst_layout id edges)
  rw [List.length_map] at len
  rw [s.ticks,f.ticks,b.ticks,len,ml]
  have := a₀.bill_bound id edges ok
  omega

theorem install (a : Plan manager d) (ok : manager.Valid)
    (port : Portal side_ φ h atlas) (edges : Incidents) :
    ∃id k t,Nonempty (Install a φ id edges h k t) ∧ Built a φ id edges h k t := by
  obtain ⟨id,j,s⟩ := stock h a.labels_nodup
  have live : ∀x∈(a.layout id edges).map Prod.fst,id x∈j.keys := by
    rw [fst_layout];exact s.spec.live
  obtain ⟨u,f⟩ := fill live
  obtain ⟨k,b⟩ := hook (room:=atRoom_) (root:=pub_) id ((written s f).where_ port)
  rw [←a.orders_eq ok] at s
  rw [←a.emitted id edges ok] at f
  rw [←a.live_marks id edges ok] at b
  have run : Install a φ id edges h k _ := ⟨j,u,_,_,_,s,f,b,rfl⟩
  exact ⟨id,k,_,⟨run⟩,run.correct ok port⟩

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
