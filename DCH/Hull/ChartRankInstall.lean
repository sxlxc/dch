module

public import DCH.Hull.ChartRankRestored
import Mathlib.Tactic

/-! Execute the carry result on the live rank headers. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

variable {j K : ℕ}

open Arena (front back)
open Kinetic.Tournament
variable {h g : ℕ} {addr : Route h → ℕ}
  {ids : List ℕ} {s t : Mem} {bs : Buckets (Route h)} {m k frame : Rows 6}

variable {q : Slot.Mem} {r : Route h} {rest : List (Route h)} {e : Slot.Table h}
  {a : ℕ} {js pre ys : List ℕ} {y z : Rows 6}

def install : Code := .seq 9 ensure publish

/-- The allocation case and the reuse case both restore the complete
rank and free lists, with a single extra cell sufficient at peak. -/
theorem install_runs (s : Mem) (heap : s.heap=m ∪ frame) (dis : m.Disjoint frame)
    (ok : Slot.Ready e m q ids bs g r rest)
    (reg : Registers s (ids.drop (plan g bs).levels) (.ptr (e.addr r)))
    (cur : s.reg 11=front ids .nil) (release : Slot.Release m (s.reg 6)) :
    let p := plan g bs
    ∃t z js,install.Runs s t (17*p.levels+45) (s.size+1) ∧ t.heap=z ∪ frame ∧
      z.Disjoint frame ∧ Slot.Release z (t.reg 6) ∧ t.reg 5=.ptr (e.addr r) ∧
      t.reg 7=front js .nil ∧ Slot.Ranked e z js (p.finish r) rest ∧
      Slot.Pool e z (q.reg 0) (q.reg 1) rest ∧ Slot.Separated e js ∧
      z.keys.card≤m.keys.card+1 ∧
      (∀i∈m,i∉ids → i≠e.addr r → z.lookup i=m.lookup i) ∧
      (∀i∈m,i∉ids → ∀row,m.lookup i=some row →
        ∃v,z.lookup i=some v ∧ ∀f : Fin 6,f≠0 → v f=row f) := by
  let p := plan g bs
  let pre := ids.take p.levels
  have len : pre.length=p.levels := by
    rw [show pre=ids.take p.levels from rfl,List.length_take,min_eq_left]
    exact (levels_le g bs).trans_eq ok.header.length.symm
  obtain ⟨u,k,a,tailIds,prep,eq,apart,all_,ext,nd,top,tail,reg',ptr,current⟩ :=
    ensure_runs s heap dis reg release (ok.header.target g)
      (ok.headers.sublist (List.drop_sublist ..))

  have now : u.reg 11=front pre (front (ids.drop p.levels) .nil) := by
    rw [current,cur,←Arena.front_append,List.take_append_drop]
  obtain ⟨seg,sep⟩ := prepared ok ext nd top tail
  obtain ⟨t,y,z,run,heapZ,patch,link,rew,table,head,src,rel⟩ :=
    publish_runs u eq reg' ptr now seg
  rw [len] at table run
  obtain ⟨ranked,pool,separate⟩ := restored ok ext patch rew sep seg.nd link table
  have unchanged (i) (hi : i∈m) (miss : i∉ids) : z.lookup i=y.lookup i := by
    apply rew.outside
    intro hit
    rcases List.mem_cons.mp hit with rfl|mem
    · exact (ext.span _ (.head _)).elim (fun h => miss (List.mem_of_mem_drop h)) (· hi)
    · exact miss (List.mem_of_mem_take mem)
  have both := Routine.seq_runs 9 prep run
  refine ⟨t,z,_,both.mono (by dsimp only [p] at *; omega) (max_le le_rfl prep.output_size),
    heapZ,rew.away (patch.disjoint apart),?_,src.trans reg'.slot,head,ranked,pool,separate,
    ?_,?_,?_⟩
  · rw [rel]
    exact rew.keep ((patch.batch (ids:=[e.addr r]) (by simp)).release all_)
  · rw [rew.keys,patch.keys];exact ext.bound
  · exact fun i hi miss ne => (unchanged i hi miss).trans
      ((patch.outside i (by simp [Ne.symm ne])).trans (ext.kept _ hi))
  · intro i hi miss row rd
    rw [unchanged i hi miss]
    exact patch.kept i row ((ext.kept i hi).trans rd)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
