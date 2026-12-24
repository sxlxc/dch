module

public import DCH.Unified.Merger.SmallSideMerger.Representation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SmallSideMerger
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine
open FingerTree24Mut (Step)
open scoped Classical


def chooseSide : Step 16 10 :=
  let left := Step.seqList [.copy 10 0,.copy 11 1,.const 0 3]
  let right := Step.seqList [.copy 11 0,.copy 10 1,.const 1 3]
  .seqList [.copy 1 2,.clear 8,.ifEq 11 8 left
    (.seq (.read 11 1 4) (.ifEq 4 8 left right))]

structure Ports (s : Mem) (side : Bool) (xs ys vs : List Cell) : Prop where
  partner : s.reg 0 = head xs
  short : s.reg 1 = head ys
  hull : s.reg 2 = head vs
  flag : s.reg 3 = bit side
  nil : s.reg 8 = .nil

variable {s : Mem} {d : Directory} {I : Inputs} {A B vs : List Cell} {h frame : Rows 10}

theorem chooseSide_runs (small : SmallSide I) (g : RawGraph d I A B vs h)
    (heap : s.heap = h ∪ frame) (pa : A.map Cell.point = I.left) (pb : B.map Cell.point = I.right)
    (left : s.reg 11 = head A) (right : s.reg 10 = head B) (top : s.reg 1 = head vs) :
    ∃ t side xs ys, (chooseSide.toRoutine 8).Runs s t 13 s.size ∧ t.heap = s.heap ∧
      Oriented I side xs ys ∧ RawGraph d I xs ys vs h ∧ Ports t side xs ys vs ∧ A ++ B ⊆ xs ++ ys := by
  let u := (s.put 2 (head vs)).put 8 .nil
  cases A with
  | nil =>
    let t := ((u.put 0 (head B)).put 1 .nil).put 3 (.scalar 0)
    have ev : chooseSide.exec s = some t := by
      simp +decide [chooseSide,Step.seqList,Step.exec,Store.put,t,u,left,right,top,head]
    exact ⟨t,false,B,[],(Step.sound _ _ ev).1,rfl,⟨pb,pa,by decide⟩,g.flip,
      by constructor <;> simp +decide [t,u,Store.put,bit,head],by simp⟩
  | cons c cs =>
    obtain ⟨r,lk,_,n⟩ := g.first.1
    change r 1 = head cs at n
    have rd : s.heap.lookup c.addr = some r := by
      rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk),lk]
    cases cs with
    | nil =>
      let t := (((u.put 4 .nil).put 0 (head B)).put 1 (.ptr c.addr)).put 3 (.scalar 0)
      have ev : chooseSide.exec s = some t := by
        simp +decide [chooseSide,Step.seqList,Step.exec,Store.put,t,u,left,right,top,rd,n,head]
      exact ⟨t,false,B,[c],(Step.sound _ _ ev).1,rfl,⟨pb,pa,by simp⟩,g.flip,
        by constructor <;> simp +decide [t,u,Store.put,bit,head],by simp [List.subset_def,or_comm]⟩
    | cons x xs =>
      have len : B.length ≤ 1 := by
        rw [SmallSide,← pa,← pb,List.length_map,List.length_map,List.length_cons,
          List.length_cons] at small
        omega
      let t := (((u.put 4 (.ptr x.addr)).put 0 (.ptr c.addr)).put 1 (head B)).put 3 (.scalar 1)
      have ev : chooseSide.exec s = some t := by
        simp +decide [chooseSide,Step.seqList,Step.exec,Store.put,t,u,left,right,top,rd,n,head]
      exact ⟨t,true,c::x::xs,B,(Step.sound _ _ ev).1,rfl,⟨pa,pb,len⟩,g,
        by constructor <;> simp +decide [t,u,Store.put,bit,head],by simp⟩

def orient : CertRefine.Program := .seq 8 staticMergeRoutine (chooseSide.toRoutine 8)

theorem orient_runs {a : Rows 10} (legal : I.Legal) (small : SmallSide I)
    (load : Loaded d I A B a) (heap : s.heap = a ∪ frame) (dis : a.Disjoint frame)
    (dir : DirStored10 d frame I.points) (cur : s.reg 0 = head A) (other : s.reg 1 = head B)
    (acc : s.reg 2 = .nil) (nil : s.reg 3 = .nil) (la : s.reg 11 = head A)
    (lb : s.reg 10 = head B) :
    ∃ t side xs ys out b, orient.Runs s t (60*(I.left.length+I.right.length)+26) s.size ∧
      t.heap = b ∪ frame ∧ b.Disjoint frame ∧ Oriented I side xs ys ∧
      RawGraph d I xs ys out b ∧ Ports t side xs ys out ∧ out ⊆ A ++ B ∧ A ++ B ⊆ xs ++ ys ∧
      Spare b (xs ++ ys) [] [] := by
  obtain ⟨pa,pb,_,unique,_,mem⟩ := load.info
  have ordA : (A.map Cell.point).Pairwise (fun p q => p.1 ≤ q.1) := by
    rw [pa,legal.1]; exact (upperChain_increasing _).imp fun lt => lt.le
  have ordB : (B.map Cell.point).Pairwise (fun p q => p.1 ≤ q.1) := by
    rw [pb,legal.2]; exact (upperChain_increasing _).imp fun lt => lt.le
  obtain ⟨ca,cb,links⟩ := load.chains dis dir
  rw [← heap] at ca cb links
  obtain ⟨u,b,out,scan,ub,db,chg,source,top,sub,vis,save⟩ :=
    staticMergeRoutine_runs s a frame A B heap dis ca cb cur other acc nil unique
      ordA ordB (fun c m => (mem c m).1) links
  rw [pa,pb] at vis
  rw [ub] at source
  obtain ⟨t,side,xs,ys,go,eq,o,g,p,inc⟩ := chooseSide_runs small
    (graph_of_scan load chg source sub vis) ub pa pb
    ((save 11 (by decide)).trans la) ((save 10 (by decide)).trans lb) top
  refine ⟨t,side,xs,ys,out,b,(Routine.seq_runs 8 scan go).mono ?_
    (max_le le_rfl scan.output_size),eq.trans ub,db,o,g,p,sub,inc,?_⟩
  · rw [← pa,← pb,List.length_map,List.length_map]
  have a := spare_scan load chg
  exact ⟨fun i r l no => a.low i r l (fun m => no (List.map_subset _ inc m)),
    a.three,a.four,a.high⟩

end DCH.Unified.Merger.SmallSideMerger
