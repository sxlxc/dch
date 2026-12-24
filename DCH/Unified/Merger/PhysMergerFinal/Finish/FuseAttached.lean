module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMachineAttach
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseWholeRun
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseStored
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseCharge
import Mathlib.Tactic

/-! Join the physical shortcut pass to a packed core and its returned report. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open SpineCore TwoPhaseEngine SpineBack SpineCore.Init
open DCH.JoinDelete.Physical (Directory)
open Codec
open TieBookWrapper (Name)
variable {dst : Data} {A J : Inputs} {K G : Finset Point} {name : Name}
  {α β δ : ℕ} {D : Directory} {actual : Heap} {flip : Bool} {point : Point}
  {win : SpineBack.Window} {full : Heap} {prior : Data}

private theorem output_disjoint {value : Word}
    (ret : Output flip D A J G point name actual g f value) : g.Disjoint f := by
  cases flip
  · obtain ⟨_,_,_,off,_⟩ := (show TieBookWrapper.Returned _ _ _ _ _ _ from ret).parts
    exact off
  exact (show actual = g ∪ f ∧ g.Disjoint f ∧ _ from ret).2.1

variable {R : ℕ} {room : R_core ≤ R} {src : Store (R+2) 10}

theorem attached (α β δ : ℕ) (top : src.reg (Repack.place room 9) = .ptr root)
    (initial : Ready J G name root x full)
    (seq : spine x = win.sites.pre ++ win.sites.mid ++ win.sites.post)
    (geo : ScheduleOK J G prior x win.sites.mid)
    (mask : Compressed x full h)
    (ret : Output flip D A J G point name src.heap h f (src.reg (Repack.place room 0)))
    (old : Stamp.GuardedArchive x J G) (solid : FirmTrees x)
    (bases : ∀ v ∈ x.all, ∀ i ∈ v.base, v.point.pt ∈ J.points ∧ i = D.base v.point.pt)
    (nextDir : DirStored10 D f J.points)
    (used : ∀ᶠ τ in levels, n ≤ Selective.Visible.charge x win (painted τ J G) τ) :
    ∃ s dst g ticks,
      (Machine.attach room).Runs (src.extend (Machine.save win)) s
        (Machine.rate*ticks + 47*win.sites.mid.length + 7)
        (src.size + 6*win.sites.mid.length) ∧
      s.reg (Machine.preserve room 9) = .ptr root ∧
      Stored (Fuse.indexed α β δ) D root J G name
        ((Fuse.indexed α β δ).pricing.balance J G dst) g ∧
      Output flip D A J G point name s.heap g f (s.reg (Machine.preserve room 0)) ∧
      ticks + energy dst ≤ energy x + 8*win.sites.mid.length ∧
      (Traversal.indexed α β).pricing.balance J G dst =
        (Traversal.indexed α β).pricing.balance J G x ∧
      n ≤ Selective.work win + 2*Selective.speed*ticks := by
  obtain ⟨frame,sp,after⟩ := Repack.frame ret
  let post := fun (u : Heap) (k : ℕ) =>
    ∃ dst g ticks,
      k = Machine.rate*ticks + 47*win.sites.mid.length + 1 ∧
      Stored (Fuse.indexed α β δ) D root J G name
        ((Fuse.indexed α β δ).pricing.balance J G dst) g ∧
      Output flip D A J G point name u g f (src.reg (Repack.place room 0)) ∧
      ticks + energy dst ≤ energy x + 8*win.sites.mid.length ∧
      (Traversal.indexed α β).pricing.balance J G dst =
        (Traversal.indexed α β).pricing.balance J G x ∧
      n ≤ Selective.work win + 2*Selective.speed*ticks
  have go (b : Machine.Board) (he : b.heap = src.heap)
      (queue : Machine.Queued root (Machine.sentinel win.sites.post) win.sites.mid b) :
      ∃ t k, Machine.program.Runs b t k (src.size + 6*win.sites.mid.length) ∧ post t.heap k := by
    have sp' : Split b.heap h frame := by rw [he]; exact sp
    obtain ⟨s,dst,q,g,ticks,exec,final,comp,ready,⟨lab⟩,spacing,energy_,bill⟩ :=
      Fuse.run initial sp' mask seq geo queue
    have size : b.size = src.size := by rw [Store.size,he];rfl
    rw [size] at exec
    have out := after _ _ final
    exact ⟨_,_,exec,dst,g,ticks,rfl,
      lab.toStored ready spacing comp old solid bases nextDir (output_disjoint out),
      out,energy_,lab.balance,measured_bound bill used⟩
  obtain ⟨s,k,exec,⟨dst,g,ticks,rfl,stored,out,paid,same,bill⟩,keep⟩ :=
    Machine.attach_runs (post:=post) top go
  exact ⟨s,dst,g,ticks,exec,(keep 9).trans top,stored,by rw [keep];exact out,paid,same,bill⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
