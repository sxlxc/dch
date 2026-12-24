module

public import DCH.Unified.Merger.MergerBands.Init
public import DCH.Unified.Merger.MergerBands.Geometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Init
open Seeding PerturbBridge

def Witness (A B : List Point) (ha : A = UpperChain A.toFinset) : Prop :=
  ∃ b : Directional A B ha, b.Runs ∧ b.Correct ∧
    ∃ gs : List (MarkerGap A.toFinset B.toFinset ∅),
      gs.map (fun m => (m.lo.1,m.hi.1)) = columns b.out ∧
      gs.length ≤ 4*(1+A.length+B.length) ∧
      InitialFamily A.toFinset B.toFinset gs b.out.cuts

theorem both_directions {I : Inputs} (legal : I.Legal) :
    ∀ᶠ t in levels, let J := evaluated t I
      ∃ ok : J.Legal, Witness J.left J.right ok.1 ∧ Witness J.right J.left ok.2 := by
  filter_upwards [supported I.points,seeded legal] with t ht seed
  obtain ⟨hs,C,hc⟩ := ht
  obtain ⟨⟨ok,a,b,ra,ca,rb,cb,_⟩,_⟩ := seed
  let J := evaluated t I
  have sub := Tie.confined (Tie.guards t.1) (I:=I) (Finset.Subset.refl _)
  have good := hs.legal (Finset.Subset.refl _) legal
  have gp : GeneralPosition J.points := by
    rw [show J = _ from paint t I C hc];exact C.gp sub good _
  have sep : Disjoint J.left.toFinset J.right.toFinset := by
    rw [show J = _ from paint t I C hc];exact C.disjoint sub _
  have swap : (Inputs.mk J.right J.left).Legal := ⟨ok.2,ok.1⟩
  exact ⟨ok,⟨a,ra,ca,initialFamily (A:=J.left) (B:=J.right) ok gp sep ra ca⟩,
    b,rb,cb,initialFamily swap (by rw [Finset.union_comm];exact gp) sep.symm rb cb⟩

theorem publish_runs {s : State} {d : Directory} {I : Inputs} {f out : Rows 10}
    {loc : LocatorTable} {ads : List ℕ} (a : Loaded s d I f out loc ads) (dir : DirStored10 d f I.points) :
    ∃ t owned root, (publishHeader.toRoutine 8).Runs s t 9 (s.size+1) ∧
      t.heap = owned ∪ out ∪ f ∧ owned.Disjoint f ∧ owned.Disjoint out ∧
      t.reg 9 = .ptr root ∧ Sources d root I loc owned ∧
      ReportPacket10 d t.heap loc (t.reg 0) I.visible ads := by
  obtain ⟨i,core,l,r,xs,ys,heap,rl,apart,sep,rep,ptr,left,right,wx,ey⟩ := a.parts
  let j := s.heap.keys.sup Nat.succ
  let header := directoryRow (.ptr i) (s.reg 32) (s.reg 16)
  let owned := (r ∪ l ∪ core).insert j header
  let t : State := ⟨((s.put 10 (.ptr j)).put 9 (.ptr j)).reg,s.heap.insert j header⟩
  have ev : publishHeader.exec s = some t := by
    simp +decide [publishHeader,Step.seqList,Step.exec,ptr,t,Store.put,j,header,directoryRow]
  have fresh : j ∉ s.heap := fresh_notMem_heap _
  have inc : Seed.Contains s.heap t.heap := fun k _ l =>
    (Finmap.lookup_insert_of_ne _ (fun (e : k = j) => fresh (e ▸ Finmap.mem_iff.mpr ⟨_,l⟩))).trans l
  rw [heap,rows_union_assoc,Finmap.mem_union,not_or] at fresh
  have dis : owned.Disjoint (out ∪ f) := rows_disjoint_insert_left sep fresh.2
  obtain ⟨do',df⟩ := rows_disjoint_union_right.mp dis
  refine ⟨t,owned,j,(Step.sound _ _ ev).1,?_,df,do',by simp [t,Store.put],
    ⟨⟨i,core,l,r,xs,ys,_,_,rep,left,right,wx,ey,rl,apart,fresh.1,rfl⟩,?_,dir.2⟩,?_⟩
  · change s.heap.insert j header = _
    rw [heap,rows_union_assoc,rows_insert_union fresh.2,← rows_union_assoc]
  · intro p m z
    obtain ⟨v,rd,_⟩ := dir.1 p m
    exact df _ (Finmap.mem_keys.mp z) (Finmap.mem_iff.mpr ⟨_,rd⟩)
  rw [show t.reg 0 = s.reg 0 by simp +decide [t,Store.put]]
  exact report_mono a.packet inc

end Init

/-- Load the two input chains, compute and publish the public hull, and
materialize the two padded chains used as directional sweep sources. -/
def initSourcesRoutine : Init.Code :=
  .seq 8 (Init.save.toRoutine 8) (.seq 8 Init.load (Init.publishHeader.toRoutine 8))

theorem initSourcesRoutine_runs (d : Directory) (I : Inputs) (s : Init.State) (frame : Rows 10)
    (aa bb : List ℕ) (legal : I.Legal) (heap : s.heap = frame)
    (dir : DirStored10 d frame I.points) (left : Packet10 d frame (s.reg 0) I.left aa)
    (right : Packet10 d frame (s.reg 1) I.right bb) :
    ∃ t owned out root loc work ads,
      initSourcesRoutine.Runs s t work (450*(1+I.left.length+I.right.length)+frame.keys.card) ∧
      t.heap = owned ∪ out ∪ frame ∧ owned.Disjoint frame ∧ out.Disjoint frame ∧
      owned.Disjoint out ∧ out.keys = ads.toFinset ∧ ads.Nodup ∧ t.reg 9 = .ptr root ∧
      Sources d root I loc owned ∧ Layout d root I loc owned ∧
      ReportPacket10 d t.heap loc (t.reg 0) I.visible ads ∧
      work + credit I ∅ 0 ≤ 450*(1+I.left.length+I.right.length) := by
  subst frame
  let u := (s.put 16 (s.reg 0)).put 32 (s.reg 1)
  have go : (Init.save.toRoutine 8).Runs s u 3 s.size :=
    (Step.sound _ _ (by simp +decide [Init.save,Step.exec,Store.put,u])).1
  have x : u.reg 16 = s.reg 0 := by simp +decide [u,Store.put]
  have y : u.reg 32 = s.reg 1 := by simp [u,Store.put]
  obtain ⟨v,out,loc,ads,load,a⟩ := Init.load_runs (aa:=aa) (bb:=bb) u legal dir
    (by rw [x];exact left) (by rw [y];exact right)
    (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put])
  obtain ⟨t,owned,root,pub,eq,df,do',ptr,rep,pkt⟩ := Init.publish_runs a dir
  have bound := credit_le I ∅ 0
  have sz := load.output_size
  have size : u.size = s.size := rfl
  refine ⟨t,owned,out,root,loc,_,ads,(Routine.seq_runs 8 go (Routine.seq_runs 8 load pub)).mono
    le_rfl ?_,eq,df,a.sep,do',a.outKeys,a.nd,ptr,rep,rep.layout,pkt,by omega⟩
  change _ ≤ _ + s.size
  omega

end DCH.Unified.Merger.MergerBands
