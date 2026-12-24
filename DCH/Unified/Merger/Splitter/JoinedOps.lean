module
public import DCH.Unified.Merger.Splitter.JoinedState
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.Full
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut ClosedTree
open CertRefine hiding Program
open FingerTree24SplitJoin (Rep C_pot_join C_split)
open scoped Classical

def joinInit : Micro := .seqList [.clear 27,.const 1 28,.copy 8 30]
def joinCode := Routine.seq 27 (joinInit.toRoutine 27) pack

theorem join_runs (s : Mem) (xs ys : Entries) (mid : List Item) (a b g f : Rows) (p q : ℕ)
    (l : Rep (s.reg 0) (s.reg 24) (s.reg 25) xs p a)
    (r : Rep (s.reg 7) (s.reg 8) (s.reg 9) ys q b)
    (n : s.reg 26 = num xs.length) (m : s.reg 10 = num ys.length)
    (pkt : Packet f mid g) (cur : s.reg 31 = firstPtr mid)
    (heap : s.heap = a ∪ b ∪ g) (d : a.Disjoint b) (dg : (a ∪ b).Disjoint g)
    (ord : ((xs ++ values mid ++ ys).map Prod.fst).Pairwise (· < ·)) :
    ∃ t h, joinCode.Runs s t 85 (f.keys.card+2*(xs.length+mid.length+ys.length)+9) ∧
      t.heap = h ∪ f ∧ h.Disjoint f ∧ JoinedRep (t.reg 0) _ (SplitterIO.joined xs (values mid) ys)
        (savedBlocks p q mid.length) h := by
  obtain ⟨ls,ml,rfl,lf,ll⟩ := l.unpack
  obtain ⟨rs,mr,rfl,rf,rl⟩ := r.unpack
  simp only [FingerTree24SplitJoin.entries,List.length_map] at n m ⊢
  obtain ⟨ag,bg⟩ := (Finmap.disjoint_union_left ..).mp dg
  have bf : b.Disjoint f := fun i x y => bg i x (below pkt y)
  let u := ((s.put 27 .nil).put 28 (.scalar 1)).put 30 (s.reg 8)
  have run : (joinInit.toRoutine 27).Runs s u 5 s.size :=
    (Step.sound _ _ (by simp +decide [joinInit,Step.seqList,Step.exec,u,Store.put])).1
  rw [Finmap.union_assoc] at heap
  have blocks : Blocks u ls mid rs p q a (b ∪ g) b f := by
    refine ⟨⟨?_,heap,(Finmap.disjoint_union_right ..).mpr ⟨d,ag⟩,?_,?_,?_,?_,?_⟩,
      ⟨?_,?_,?_⟩,?_,bf,framePacket pkt bg,?_,?_⟩
    all_goals simp +decide [u,Store.put,shape ml,shape mr,lf,ll,rf,rl,n,m,cur,
      FingerTree24SplitJoin.endWord,firstPtr,lastPtr,num]
  have v : SplitterJoin.Valid (SplitterIO.joined (values ls) (values mid) (values rs))
      ls.length (ls.length+mid.length) := by
    refine ⟨⟨by omega,?_,?_,?_⟩⟩ <;> simp [SplitterIO.joined,values]
  obtain ⟨t,h,save,ht,df,_,z⟩ := pack_runs blocks (by simp [values,FingerTree24SplitJoin.entries]) ord v
  have sz : s.size ≤ f.keys.card+2*(ls.length+mid.length+rs.length) := blocks.size
  exact ⟨t,h,(Routine.seq_runs 27 run save).mono le_rfl
    (by change max s.size (s.size+9) ≤ _;omega),ht,df,z⟩

def stageOne : Micro := .seqList [.copy 0 1,.copy 24 6,.copy 7 24,.copy 8 25]
def stageTwo : Micro := .seq (.copy 24 1) (.copy 25 6)
def dispose : Code := Routine.seq 27 (stageOne.toRoutine 27) <|
  Routine.seq 27 (reclaimTreeRoutine.bank 22) <| Routine.seq 27 (stageTwo.toRoutine 27)
    (reclaimTreeRoutine.bank 22)

theorem dispose_runs {s : Mem} {xs zs : List Item} {a b f : Rows} {p q : ℕ}
    (left : OpenShape (s.reg 0) xs p a) (head : s.reg 24 = firstPtr xs)
    (right : Side s.reg zs q b) (heap : s.heap = a ∪ (b ∪ f)) (d : a.Disjoint (b ∪ f))
    (e : b.Disjoint f) :
    ∃ t, dispose.Runs s t (22*(a.keys.card+b.keys.card)+35) s.size ∧ t.heap = f := by
  let u := (((s.put 1 (s.reg 0)).put 6 (s.reg 24)).put 24 (s.reg 7)).put 25 (s.reg 8)
  have cp : (stageOne.toRoutine 27).Runs s u 7 s.size :=
    (Step.sound _ _ (by simp +decide [stageOne,Step.seqList,Step.exec,u,Store.put])).1
  obtain ⟨v,go,hv⟩ := reclaimTreeRoutine_runs (u:=u.base (R:=10) (K:=22))
    (show OpenShape (u.reg 1) xs p a by simp +decide [u,Store.put,left])
    (show u.reg 6 = firstPtr xs by simp +decide [u,Store.put,head]) heap d
  let y := v.extend (u.extra (R:=10) (K:=22))
  have one := reclaimTreeRoutine.bank_runs (u.extra (R:=10) (K:=22)) go
  rw [Store.extend_base] at one
  have rt : y.reg 24 = s.reg 7 := by
    change y.reg (Fin.natAdd 10 (14 : Fin 22)) = _
    simp only [y,Store.extend,Fin.addCases_right,Store.extra]
    simp +decide [u,Store.put,show Fin.natAdd 10 (14 : Fin 22) = 24 by rfl]
  have hd : y.reg 25 = s.reg 8 := by
    change y.reg (Fin.natAdd 10 (15 : Fin 22)) = _
    simp only [y,Store.extend,Fin.addCases_right,Store.extra]
    simp +decide [u,Store.put,show Fin.natAdd 10 (15 : Fin 22) = 25 by rfl]
  let z := (y.put 1 (y.reg 24)).put 6 (y.reg 25)
  have set : (stageTwo.toRoutine 27).Runs y z 3 y.size :=
    (Step.sound _ _ (by simp +decide [stageTwo,Step.exec,z,Store.put])).1
  obtain ⟨t,run,out⟩ := reclaimTreeRoutine_runs (u:=z.base (R:=10) (K:=22))
    (show OpenShape (z.reg 1) zs q b by simp +decide [z,Store.put,rt,right.shape])
    (show z.reg 6 = firstPtr zs by simp [z,Store.put,hd,right.left]) hv e
  have two := reclaimTreeRoutine.bank_runs (z.extra (R:=10) (K:=22)) run
  rw [Store.extend_base] at two
  have sz : y.size ≤ s.size := one.output_size
  exact ⟨_,(Routine.seq_runs 27 cp (Routine.seq_runs 27 one (Routine.seq_runs 27 set two))).mono
    (by omega) (by change max s.size (max s.size (max y.size y.size)) ≤ _;omega),out⟩

def reclaimJoined := Routine.seq 27 unpack (Routine.seq 27 sweep dispose)

theorem reclaim_joined {s : Mem} {es c phi h f} (r : JoinedRep (s.reg 0) es c phi h)
    (heap : s.heap = h ∪ f) (d : h.Disjoint f) :
    ∃ t, reclaimJoined.Runs s t (22*(1+h.keys.card)) s.size ∧ t.heap = f := by
  obtain ⟨v,xs,ys,zs,p,q,a,g,b,run,u,_,_,_,_,_,_,card⟩ := unpack_runs r heap d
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

end DCH.Unified.Merger.Splitter.Full
