module

public import DCH.Unified.Merger.SmallSideMerger.Output
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SmallSideMerger
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine
open FingerTree24Mut (Step)
open scoped Classical


def gather : CertRefine.Program := repeatWhileNeq 11 8 8 (collect.toRoutine 8)

def delta (I : Inputs) (vs : List Cell) :=
  (vs.reverse.map Cell.point).filter fun p => decide (p ∉ I.visible)

theorem delta_cons (I : Inputs) (c : Cell) (cs : List Cell) (ps : List Point) :
    delta I cs ++ addPoint I c ps = delta I (c::cs) ++ ps := by
  by_cases m : c.point ∈ I.visible <;> simp [delta,addPoint,m]

variable {s : Mem} {d : Directory} {loc : LocatorTable} {base rows : Rows 10} {ps : List Point}
    {ads : List ℕ} {I J : Inputs} {vs : List Cell}

theorem gather_runs (a : Acc d loc base s rows ps ads)
    (cur : s.reg 11 = head vs) (nil : s.reg 8 = .nil)
    (src : Copy.Source base (.report 4) vs)
    (mask : ∀ c ∈ vs, Marked base I c) (based : Based d vs)
    (named : ∀ c ∈ vs, c.point ∉ I.visible → c.addr = loc.locate c.point) :
    ∃ t out is, gather.Runs s t (18*vs.length+1) (s.size+vs.length) ∧
      Acc d loc base t out (delta I vs ++ ps) is ∧ t.reg 9 = s.reg 9 := by
  induction vs generalizing s rows ps ads with
  | nil => exact ⟨s,rows,ads,whileNeq_done (cur.trans nil.symm),a,rfl⟩
  | cons c cs ih =>
    obtain ⟨⟨r,lk,b,n⟩,_,tl⟩ := src
    have diff : s.reg 11 ≠ s.reg 8 := by simp [cur,head,nil]
    obtain ⟨u,part,js,go,z,atNext,zero,ptr⟩ := collect_runs a cur nil lk b
      (mask _ List.mem_cons_self) (based _ List.mem_cons_self) (named _ List.mem_cons_self)
    obtain ⟨t,out,is,run,acc,top⟩ := ih z (atNext.trans n) zero tl
      (fun _ m => mask _ (.tail _ m)) (fun _ m => based _ (.tail _ m))
      (fun _ m => named _ (.tail _ m))
    rw [delta_cons] at acc
    have su := go.output_size
    exact ⟨t,out,is,(whileNeq_step diff go run).mono (by rw [List.length_cons];omega)
      (by rw [List.length_cons];omega),acc,top.trans ptr⟩

def collectReport : CertRefine.Program :=
  .seq 8 Copy.init (.seq 8 gather (rCopy 1 0))

theorem collectReport_runs {frame owned : Rows 10} {i : ℕ}
    (z : Published d J vs frame s i owned) (mask : VisibleSet d frame I J)
    (last : s.reg 11 = lastPtr vs)
    (named : ∀ c ∈ vs, c.point ∉ I.visible → c.addr = loc.locate c.point) :
    ∃ t out is, collectReport.Runs s t (18*vs.length+7) (s.size+vs.length) ∧
      t.heap = owned ∪ out ∪ frame ∧ out.Disjoint frame ∧ owned.Disjoint out ∧
      out.keys = is.toFinset ∧ is.Nodup ∧ t.reg 9 = .ptr i ∧
      ReportPacket10 d t.heap loc (t.reg 0) (I.report J) is := by
  let u := (s.put 8 .nil).put 1 .nil
  have ini : Copy.init.Runs s u 3 s.size :=
    (Routine.seq_runs 8 (rClear_runs s 8) (rClear_runs (s.put 8 .nil) 1)).mono
      le_rfl (max_le le_rfl le_rfl)
  have empty : Acc d loc s.heap u ∅ [] [] :=
    ⟨by change s.heap = ∅ ∪ s.heap;simp,fun _ m _ => Finmap.notMem_empty m,
      by simp,by simp,show u.reg 1 = .nil by simp [u,Store.put]⟩
  have marks (c) (m : c ∈ vs.reverse) : Marked s.heap I c := by
    have mc := List.mem_reverse.mp m
    obtain ⟨r,l,flag⟩ := mask c.point (Tie.visible_point (z.order ▸ List.mem_map_of_mem mc))
    exact ⟨r,by rw [z.heap,z.based c mc];exact under z.dis l,flag⟩
  obtain ⟨v,out,is,run,a,ptr⟩ := gather_runs empty
    (by simp +decide [u,Store.put,last,lastPtr]) (by simp +decide [u,Store.put])
    (reverse_source z.src z.back) marks (fun _ m => z.based _ (List.mem_reverse.mp m))
    (fun _ m => named _ (List.mem_reverse.mp m))
  let t := v.put 0 (v.reg 1)
  have sep := a.sep
  rw [z.heap,rows_disjoint_union_right] at sep
  have hv := run.output_size
  have su : u.size = s.size := rfl
  rw [List.length_reverse] at run hv
  refine ⟨t,out,is,(Routine.seq_runs 8 ini (Routine.seq_runs 8 run (rCopy_runs v 1 0))).mono
    (by omega) (by omega),?_,sep.2,rows_disjoint_comm sep.1,a.keys,a.nd,?_,?_⟩
  · change v.heap = _
    rw [a.heap,z.heap,← rows_union_assoc,rows_union_comm sep.1]
  · simp +decide [t,Store.put,ptr,u,z.root]
  have pkt := a.packet
  rw [delta,List.reverse_reverse,z.order,List.append_nil] at pkt
  rw [show t.reg 0 = v.reg 1 by simp [t,Store.put]]
  apply move_packet pkt
  intro j m
  change v.heap.lookup j = _
  rw [a.heap,Finmap.lookup_union_left (Finmap.mem_keys.mp (a.keys.symm ▸ List.mem_toFinset.mpr m))]

end DCH.Unified.Merger.SmallSideMerger
