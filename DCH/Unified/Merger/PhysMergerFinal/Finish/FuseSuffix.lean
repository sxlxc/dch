module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseAttached
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RepackBefore
import Mathlib.Tactic

/-! Compose publication, compressed-locator restoration and the shortcut pass. -/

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

variable {N count peak priorCharge : ℕ} {room : R_core ≤ Finish.width N}
  {jobName : Name} {xs : List Point} {side : Bool} {start finish_ : Start.Memory}
  {job : Start.Work root A J K G jobName side flip point xs h f start finish_}
  {m y : Finish.State N} {action : Repair.Suite} {masks : ℕ → Prop}

/-- Save the site interval across publication and local repacking. -/
def suffix (room : R_core ≤ Finish.width N) (flip : Bool) (action : Repair.Suite) :
    Routine (Finish.width N+2+2) 10 :=
  let tail := Routine.seq (Repack.place room 8)
    ((Finish.finish N flip action).bank 2) (Repack.restore room)
  .seq (Machine.preserve room 8) (Machine.capture N)
    (.seq (Machine.preserve room 8) (tail.bank 2) (Machine.attach room))

theorem suffix_runs
    (cap : ∀ v r : Fin 2 → Word, (Machine.capture N).Runs ((m.extend v).extend r)
      ((m.extend v).extend (Machine.save win)) 4 m.size)
    (exec : (Finish.finish N flip action).Runs m y count peak)
    (top : y.reg (peelPorts room 9) = .ptr root)
    (entry : Shallow (Fuse.indexed α β δ) D root A K jobName priorCharge h job.x point)
    (initial : Ready J G name root x full)
    (seq : spine x = win.sites.pre ++ win.sites.mid ++ win.sites.post)
    (geo : ScheduleOK J G job.x x win.sites.mid)
    (mask : Packed masks full actual)
    (safe : Repack.sound x masks) (data : MaskData job x masks)
    (ret : Output flip D A J G point name y.heap actual f (y.reg (peelPorts room 0)))
    (old : Stamp.GuardedArchive x J G) (solid : FirmTrees x)
    (bases : ∀ v ∈ x.all, ∀ i ∈ v.base, v.point.pt ∈ J.points ∧ i = D.base v.point.pt)
    (nextDir : DirStored10 D f J.points)
    (used : ∀ᶠ τ in levels, n ≤ Selective.Visible.charge x win (painted τ J G) τ)
    (r : Fin 2 → Word) :
    ∃ s dst g ticks,
      (suffix room flip action).Runs ((m.extend (Repack.save job.lo job.hi)).extend r) s
        (count + 26*xs.length + Machine.rate*ticks + 47*win.sites.mid.length + 85)
        (peak + 6*win.sites.mid.length) ∧
      s.reg (Machine.preserve room 9) = .ptr root ∧
      Stored (Fuse.indexed α β δ) D root J G name
        ((Fuse.indexed α β δ).pricing.balance J G dst) g ∧
      Output flip D A J G point name s.heap g f (s.reg (Machine.preserve room 0)) ∧
      ticks + energy dst ≤ energy x + 8*win.sites.mid.length ∧
      (Traversal.indexed α β).pricing.balance J G dst =
        (Traversal.indexed α β).pricing.balance J G x ∧
      n ≤ Selective.work win + 2*Selective.speed*ticks := by
  obtain ⟨outer,sp,after⟩ := Repack.frame ret
  obtain ⟨base,extra,tab,live,ov⟩ := initial.graph
  obtain ⟨z,h',repack,rt,value,comp,split⟩ :=
    Repack.restore_before room entry live ov initial.top mask safe data y top sp
  have out : Output flip D A J G point name z.heap h' f (z.reg (Repack.place room 0)) := by
    rw [value]
    exact after _ _ split
  obtain ⟨s,dst,g,ticks,run,head,stored,out,paid,same,bill⟩ :=
    attached α β δ rt initial seq geo comp out old solid bases nextDir used
  have saved := cap (Repack.save job.lo job.hi) r
  have finish := Routine.bank_runs _ (Repack.save job.lo job.hi) exec
  rw [job.patch_length] at repack
  have both := Routine.seq_runs (Repack.place room 8) finish repack
  have packed := Routine.bank_runs _ (Machine.save win) both
  have rest := Routine.seq_runs (Machine.preserve room 8) packed run
  have all := Routine.seq_runs (Machine.preserve room 8) saved rest
  refine ⟨s,dst,g,ticks,all.mono (by omega) ?_,head,stored,out,paid,same,bill⟩
  have := exec.input_size
  have := exec.output_size
  have := repack.output_size
  omega

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
