module
public import DCH.Unified.Merger.SplitterFast.Layout
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical

open Splitter.Full (Side pivot protect overlay protect_runs Flipped flipHeap flip_runs flipStep preserve
  insertFee weighted scaled Output cutPorts cutEnd shape)

open Splitter.Full (below dispose dispose_runs sweep sweep_runs)
def joinInit : Micro := .seqList [.clear 27,.const 1 28,.copy 8 30]
def joinCode := Routine.seq 27 (joinInit.toRoutine 27) saveJoined

theorem join_base (s : Mem) (xs ys : Entries) (mid : List Item) (a b g f : Rows) (p q : ℕ)
    (l : Rep (s.reg 0) (s.reg 24) (s.reg 25) xs p a)
    (r : Rep (s.reg 7) (s.reg 8) (s.reg 9) ys q b)
    (pkt : Packet f mid g) (cur : s.reg 31 = firstPtr mid)
    (heap : s.heap = a ∪ b ∪ g) (d : a.Disjoint b) (dg : (a ∪ b).Disjoint g)
    (ord : ((xs ++ values mid ++ ys).map Prod.fst).Pairwise (· < ·)) :
    ∃ t h, joinCode.Runs s t 35 (f.keys.card+2*(xs.length+mid.length+ys.length)+9) ∧
      t.heap = h ∪ f ∧ h.Disjoint f ∧ Wrapped true JoinedRep (t.reg 0) _ (SplitterIO.joined xs (values mid) ys)
        (joinedPhi p q xs.length mid.length ys.length) h := by
  obtain ⟨ls,ml,rfl,lf,ll⟩ := l.unpack
  obtain ⟨rs,mr,rfl,rf,rl⟩ := r.unpack
  simp only [FingerTree24SplitJoin.entries,List.length_map]
  obtain ⟨ag,bg⟩ := (Finmap.disjoint_union_left ..).mp dg
  have bf : b.Disjoint f := fun i x y => bg i x (below pkt y)
  let u := ((s.put 27 .nil).put 28 (.scalar 1)).put 30 (s.reg 8)
  have run : (joinInit.toRoutine 27).Runs s u 5 s.size :=
    (Step.sound _ _ (by simp +decide [joinInit,Step.seqList,Step.exec,u,Store.put])).1
  rw [Finmap.union_assoc] at heap
  have blocks : Blocks u ls mid rs p q a (b ∪ g) b f := by
    refine ⟨⟨?_,heap,(Finmap.disjoint_union_right ..).mpr ⟨d,ag⟩,?_,?_,?_,?_⟩,
      ⟨?_,?_,?_⟩,bf,framePacket pkt bg,?_,?_⟩
    all_goals simp +decide [u,Store.put,shape ml,shape mr,lf,ll,rf,rl,cur,
      FingerTree24SplitJoin.endWord,firstPtr,lastPtr]
  have v : SplitterJoin.Valid (SplitterIO.joined (values ls) (values mid) (values rs))
      ls.length (ls.length+mid.length) := by
    refine ⟨⟨by omega,?_,?_,?_⟩⟩ <;> simp [SplitterIO.joined,values]
  obtain ⟨t,h,save,ht,df,_,z⟩ := saveJoined_runs blocks (by simp [values,FingerTree24SplitJoin.entries]) ord v
  have sz : s.size ≤ f.keys.card+2*(ls.length+mid.length+rs.length) := blocks.size
  exact ⟨t,h,(Routine.seq_runs 27 run save).mono le_rfl
    (by change max s.size (s.size+1) ≤ _;omega),ht,df,z⟩

def reclaimJoined := Routine.seq 27 (resetCursors.toRoutine 27) (Routine.seq 27 sweep dispose)

theorem reclaim_joined {s : Mem} {es c phi h f} {u : Mem} {v : Regs} (k : Restored u s v true) (r : JoinedRep v es c phi h)
    (heap : s.heap = h ∪ f) (d : h.Disjoint f) :
    ∃ t, reclaimJoined.Runs s t (50*(1+h.keys.card)) s.size ∧ t.heap = f := by
  obtain ⟨v,xs,ys,zs,p,q,a,g,b,run,u,_,_,_,_,_,_,card⟩ := reset_runs k r heap d
  obtain ⟨pkt,dis⟩ := u.whole
  obtain ⟨y,go,eq,k⟩ := sweep_runs pkt rfl u.cursor u.left.null
  have side : Side y.reg zs q b := ⟨by rw [k 7 (by decide)];exact u.side.shape,
    (k 8 (by decide)).trans u.side.left,(k 9 (by decide)).trans u.side.right⟩
  obtain ⟨t,done_,out⟩ := dispose_runs (s:=y) (p:=p) (xs:=xs)
    (by rw [k 0 (by decide)];exact u.left.shape) ((k 24 (by decide)).trans u.left.left)
    side eq dis u.dis
  have := run.output_size
  have := go.output_size
  exact ⟨t,(Routine.seq_runs 27 run (Routine.seq_runs 27 go done_)).mono (by omega) (by omega),out⟩
