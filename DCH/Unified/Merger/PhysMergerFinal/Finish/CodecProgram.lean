module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecLoop
import Mathlib.Tactic

/-! Encode both lanes after creation or decode them before reclamation.
The report head and root registers, and every heap key, are preserved. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

def load (d : Bool) : Micro := .seqList [.read 9 (if d then 1 else 0) 2,
  .clear 5,.clear 6,.const 1 7]

def half (enc d : Bool) : Code := .seq 6 ((load d).toRoutine 6) (scan enc)

def both (enc : Bool) : Code := .seq 6 (half enc false) (half enc true)

def amount (x : Data) := 20 * x.all.length + 19

theorem half_run (a : Rows x root h) (top : s.reg 9 = .ptr root)
    (mask : Progress x enc (x.lane d ++ ys) h s.heap)
    (nd : ((x.lane d ++ ys).map Loc.addr).Nodup) :
    ∃ t, (half enc d).Runs s t (20*(x.lane d).length+9) s.size ∧
      Progress x enc ys h t.heap ∧ Into s t := by
  have rd := (mask.keep (show ¬Masked x enc (x.lane d ++ ys) root from
    fun m => a.free m.1.addr)).trans a.header
  let w := front ((x.lane d).map Loc.addr)
  let t := (((s.put 2 w).put 5 .nil).put 6 .nil).put 7 (.scalar 1)
  have exec : (load d).exec s = some t := by
    cases d <;> simp +decide [load,Step.seqList,Step.exec,t,top,rd,DisjointCore.headerRow,w]
  have setup : ((load d).toRoutine 6).Runs s t 7 s.size := (Step.sound _ _ exec).1
  have ready : Starts t [] (x.lane d) := by simp +decide [t,Starts,Ready,before,optPtr,w,Store.put]
  obtain ⟨_,run,p,keep⟩ := scan_run (s:=t) a (d:=d) (by simp) mask nd ready
  have into : Into s t := by simp +decide [Into,t,Store.put]
  exact ⟨_,(Routine.seq_runs 6 setup run).mono (by omega) (by change max s.size s.size ≤ s.size;omega),
    p,keep.1.trans into.1,keep.2.trans into.2⟩

theorem both_run (a : Rows x root h) (top : s.reg 9 = .ptr root)
    (mask : Progress x enc x.all h s.heap) :
    ∃ t, (both enc).Runs s t (amount x) s.size ∧ Progress x enc [] h t.heap ∧ Into s t := by
  obtain ⟨u,first,left,reg⟩ := half_run (d:=false) (ys:=x.lane true) a top mask a.unique
  obtain ⟨t,second,out,keep⟩ := half_run (s:=u) (enc:=enc) (d:=true) (ys:=[]) a
    (reg.2.trans top) (by simpa using left) (by simpa using a.lane true)
  exact ⟨_,(Routine.seq_runs 6 first second).mono
    (by simp [amount,Data.all];omega) (by simpa using first.output_size),
    out,keep.1.trans reg.1,keep.2.trans reg.2⟩

theorem Packed_self {D : ℕ → Prop} (no : ∀ i, ¬ D i) (h : Heap) : Packed D h h := by
  refine ⟨fun i => ?_⟩
  cases h.lookup i <;> simp [compress,no]

theorem encode_run (a : Rows x root s.heap) (top : s.reg 9 = .ptr root) :
    ∃ t, (both true).Runs s t (amount x) s.size ∧ Compressed x s.heap t.heap ∧ Into s t := by
  obtain ⟨_,run,p,keep⟩ := both_run (enc:=true) a top
    (Packed_self (fun _ n => n.2 n.1.addr) _)
  exact ⟨_,run,p.change (fun _ _ => by simp [Masked]),keep⟩

theorem decode_run (a : Rows x root h) (top : s.reg 9 = .ptr root)
    (mask : Compressed x h s.heap) :
    ∃ t, (both false).Runs s t (amount x) s.size ∧ t.heap = h ∧ Into s t := by
  obtain ⟨_,run,p,keep⟩ := both_run (enc:=false) a top (mask.change
    (fun _ _ => ⟨fun hit => ⟨hit,hit.addr⟩,fun m => m.1⟩))
  exact ⟨_,run,p.unique (Packed_self (fun _ n => by simp [Masked] at n) _),keep⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
