module
public import DCH.Unified.Merger.SplitterFast.Credit
public import DCH.Unified.Merger.SplitterFast.Ends
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical


def C_mut := K_del*extendCost + C_pot_ins*(C_del+16) + C_open + 10
def C_build := K_del*(extendCost+12) + K_del*13 + C_open
variable {s : Mem} {xs : List Item} {p : ℕ} {h f : Rows} {es : Entries}

theorem readyOfRep (a : Rep (s.reg 0) (s.reg 24) (s.reg 25) es p h)
    (heap : s.heap = h ∪ f) (d : h.Disjoint f) (nil : s.reg 27 = .nil)
    (unit : s.reg 28 = .scalar 1) :
    ∃ xs, values xs = es ∧ Ready s xs p h f := by
  obtain ⟨xs,m,rfl,l,r⟩ := a.unpack
  exact ⟨xs,rfl,Full.shape m,heap,d,by simpa [FingerTree24SplitJoin.endWord,firstPtr] using l,
    by simpa [FingerTree24SplitJoin.endWord,lastPtr] using r,nil,unit⟩

theorem ofList_fast_runs (pkt : Packet f xs s.heap) (cur : s.reg 31 = firstPtr xs)
    (ord : (xs.map Item.key).Pairwise (· < ·)) :
    ∃ t q g w, ofListRoutine.Runs s t w (f.keys.card+2*xs.length+1) ∧
      t.heap = g ∪ f ∧ g.Disjoint f ∧ Rep (t.reg 0) (t.reg 24) (t.reg 25) (values xs) q g ∧
      w + openPhi (values xs) q ≤ C_build*(1+xs.length) := by
  obtain ⟨t,ys,q,g,w,run,b,eq,fee⟩ := ofListRoutine_runs pkt cur ord
  refine ⟨t,q,g,w,run,b.heap,b.disj,eq ▸ SplitterIO.endpoints b,?_⟩
  have a := Full.scaled (p:=0) (by rw [Nat.mul_zero,zero_add];exact fee :
    w+C_pot_ins*q ≤ C_pot_ins*0+((extendCost+12)*xs.length+13))
  rw [Nat.mul_zero,zero_add,Nat.mul_add,← Nat.mul_assoc] at a
  have l := openPhi_le_linear (values xs) q
  rw [values,List.length_map] at l
  rw [C_build,Nat.add_mul,Nat.add_mul,Nat.mul_add,Nat.mul_add (K_del*13),mul_one,mul_one]
  unfold scale at l;unfold values;omega

theorem extendLeft_ready_runs (b : Rep (s.reg 0) (s.reg 24) (s.reg 25) es p h)
    (heap : s.heap = h ∪ f) (d : h.Disjoint f) (nil : s.reg 27 = .nil)
    (unit : s.reg 28 = .scalar 1) {k : ℝ} {v : Word}
    (key : s.reg 2 = .scalar k) (pay : s.reg 3 = v) (ord : ∀ x ∈ es, k < x.1) :
    let us := (k,v)::es
    ∃ t q g w, growLeft.Runs s t w (f.keys.card+2*(es.length+1)+1) ∧
      t.heap = g ∪ f ∧ g.Disjoint f ∧ Rep (t.reg 0) (t.reg 24) (t.reg 25) us q g ∧
      w + openPhi us q ≤ openPhi es p + C_mut := by
  obtain ⟨xs,rfl,a⟩ := readyOfRep b heap d nil unit
  obtain ⟨t,j,q,g,w,r,u,_,fee⟩ := growLeft_runs a key pay
    (fun x hx => ord (x.key,x.payload) (List.mem_map_of_mem hx))
  refine ⟨t,q,g,w,by simpa [values] using r,u.heap,u.disj,by simpa [values] using u.rep,?_⟩
  have := Full.scaled fee
  have := sizeCredit_extend xs.length
  simp only [openPhi,scale,values,List.length_map,List.length_cons,C_mut]
  omega

theorem extendRight_ready_runs (b : Rep (s.reg 0) (s.reg 24) (s.reg 25) es p h)
    (heap : s.heap = h ∪ f) (d : h.Disjoint f) (nil : s.reg 27 = .nil)
    (unit : s.reg 28 = .scalar 1) {k : ℝ} {v : Word}
    (key : s.reg 2 = .scalar k) (pay : s.reg 3 = v) (ord : ∀ x ∈ es, x.1 < k) :
    let us := es ++ [(k,v)]
    ∃ t q g w, growRight.Runs s t w (f.keys.card+2*(es.length+1)+1) ∧
      t.heap = g ∪ f ∧ g.Disjoint f ∧ Rep (t.reg 0) (t.reg 24) (t.reg 25) us q g ∧
      w + openPhi us q ≤ openPhi es p + C_mut := by
  obtain ⟨xs,rfl,a⟩ := readyOfRep b heap d nil unit
  obtain ⟨t,j,q,g,w,r,u,_,fee⟩ := growRight_runs a key pay
    (fun x hx => ord (x.key,x.payload) (List.mem_map_of_mem hx))
  refine ⟨t,q,g,w,by simpa [values] using r,u.heap,u.disj,by simpa [values] using u.rep,?_⟩
  have := Full.scaled fee
  have := sizeCredit_extend xs.length
  simp only [openPhi,scale,values,List.length_map,List.length_append,List.length_cons,List.length_nil,zero_add,C_mut]
  omega

theorem reclaimOpen_fast_runs (b : Rep (s.reg 0) (s.reg 24) (s.reg 25) es p h)
    (heap : s.heap = h ∪ f) (d : h.Disjoint f) :
    ∃ t, Splitter.reclaimOpenRoutine.Runs s t (22*h.keys.card+15) s.size ∧ t.heap = f := by
  obtain ⟨xs,m,_,l,_⟩ := b.unpack
  let u := (s.put 1 (s.reg 0)).put 6 (s.reg 24)
  have cp : ((Step.seqList (R:=32) (F:=10) [.copy 0 1,.copy 24 6]).toRoutine 27).Runs s u 3 s.size :=
    (Step.sound _ _ (by simp +decide [Step.seqList,Step.exec,Store.put,u])).1
  have root : OpenShape (u.reg 1) xs p h := by simp +decide [u,Store.put,Full.shape m]
  have head : u.reg 6 = firstPtr xs := by simp [u,Store.put,l,FingerTree24SplitJoin.endWord,firstPtr]
  obtain ⟨t,run,out⟩ := reclaimTreeRoutine_runs (u:=u.base (R:=10) (K:=22)) root head heap d
  have br := reclaimTreeRoutine.bank_runs (u.extra (R:=10) (K:=22)) run
  rw [Store.extend_base] at br
  exact ⟨_,(Routine.seq_runs 27 cp br).mono (by omega)
    (by change max s.size s.size ≤ s.size;omega),out⟩
