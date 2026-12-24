module
public import DCH.Unified.Merger.SplitterFast.Scan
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

def drainCode := seq flipCode (protect prependCode preserve)
def finishCode := seq (liftCode (pivotStep.toRoutine 27)) (seq drainCode chooseCopy)
def finishFee := K_del+insertFee+140

variable {s : Mem} {xs ys zs : List Item} {p q i : ℕ} {a g b f : Rows} {m : Item}

theorem drain_runs (u : Blocks s xs ys zs p q a g b f) (r : pivot s m)
    (flag : s.reg 29 = .scalar 1) (idx : s.reg 15 = num (i-xs.length))
    (ord : ((ys ++ zs).map Item.key).Pairwise (· < ·)) :
    ∃ t rs q' h w, Run drainCode s t w (f.keys.card+2*length3 xs ys zs+1) ∧
      Pair t rs xs q' p h a f ∧ values rs = values (ys ++ zs) ∧
      pivot t m ∧ t.reg 29 = .scalar 1 ∧ t.reg 15 = num (i-xs.length) ∧
      w+scale*q' ≤ scale*q+packetFee*ys.length+K_del+62 := by
  obtain ⟨v,flip,k⟩ := flip_runs s
  obtain ⟨h,o,pkt,side,d,cur⟩ := u.turn k
  obtain ⟨z,rs,q',j,w,go,op,eq,cost⟩ := prepend_runs o pkt cur ord
  obtain ⟨t,run,pair,piv,_,fl,rk⟩ := retain go op side d (k.pivot r)
  have sz := u.size
  have card := u.left.card_le
  refine ⟨t,rs,q',j,_,((lifted flip).seq run).mono le_rfl ?_,pair,eq,piv,
    fl.trans ((k.keep 29 (by decide)).trans flag),rk.trans ((k.keep 15 (by decide)).trans idx),by omega⟩
  rw [rows_union_card d]
  unfold length3 at *;omega

theorem read_pivot (u : Blocks s xs ys zs p q a g b f)
    (pt : s.reg 21 = ptr (xs ++ ys ++ zs) i) (rank : s.reg 15 = num (i-xs.length))
    (lo : 0 < i) (hi : i ≤ (xs ++ ys ++ zs).length) :
    ∃ t m, (pivotStep.toRoutine 27).Runs s t 7 s.size ∧ Blocks t xs ys zs p q a g b f ∧
      pivot t m ∧ t.reg 29 = .scalar 1 ∧ t.reg 15 = num (i-xs.length) ∧
      (values (xs ++ ys ++ zs))[i-1]? = some (m.key,m.payload) ∧ s.reg 21 ≠ s.reg 27 := by
  have bound : i-1 < (xs ++ ys ++ zs).length := by omega
  let m := (xs ++ ys ++ zs)[i-1]
  obtain ⟨_,st⟩ := u.stage
  obtain ⟨row,lk,key,pay⟩ := st.access.2 m (List.getElem_mem bound)
  have addr : s.reg 21 = .ptr m.addr := pt.trans (ptr_item lo hi)
  let t := (((s.put 1 (.ptr m.addr)).put 2 (.scalar m.key)).put 3 m.payload).put 29 (.scalar 1)
  have run : (pivotStep.toRoutine 27).Runs s t 7 s.size :=
    (Step.sound _ _ (by simp +decide [pivotStep,Step.seqList,Step.exec,addr,lk,key,pay,t,Store.put])).1
  have k : Preserved s t := by
    refine ⟨rfl,fun j hj => ?_⟩
    simp [t,Store.put,Function.update_apply];split_ifs <;> first | rfl | omega
  refine ⟨t,m,run,u.keep k,?_,?_,?_,?_,by simp [addr,u.left.null]⟩
  all_goals first | (rw [values,List.getElem?_map,List.getElem?_eq_getElem bound];rfl) | simp +decide [pivot,t,Store.put,rank]

theorem finish_runs {es : Entries} (u : Blocks s xs ys zs p q a g b f)
    (pt : s.reg 21 = ptr (xs ++ ys ++ zs) i) (rank : s.reg 15 = num (i-xs.length))
    (pos : i = xs.length ∨ i = xs.length+1) (lo : 0 < i) (hi : i ≤ es.length)
    (eq : values (xs ++ ys ++ zs) = es) (ord : (es.map Prod.fst).Pairwise (· < ·)) :
    ∃ t m z w, Run finishCode s t w (f.keys.card+2*es.length+3) ∧
      Output t (es.take i) (es.drop (i-1)) m f z ∧ es[i-1]? = some (m.key,m.payload) ∧
      s.reg 21 ≠ s.reg 27 ∧ w+z ≤ savedBlocks p q ys.length+finishFee := by
  have len := size_eq eq
  obtain ⟨v,m,read,uv,r,fl,rk,idx,ne⟩ := read_pivot u pt rank lo (by omega)
  rw [eq] at idx
  have sort : ((xs ++ (ys ++ zs)).map Item.key).Pairwise (· < ·) := by
    rw [←eq] at ord
    simpa [values,Function.comp_def] using ord
  rw [List.map_append,List.pairwise_append] at sort
  obtain ⟨y,rs,q',h,w,drain,pair,vals,pr,flag,ir,fee⟩ := drain_runs uv r fl rk sort.2.1
  have full : values xs ++ values rs = es := by rw [vals,←eq];simp [values]
  obtain ⟨t,z,k,run,out,cost⟩ := choose_runs pair pr flag ir pos lo full idx ord
  have size := u.size
  have sz : length3 xs ys zs = es.length := by simpa [length3,Nat.add_assoc] using len
  have le := Nat.mul_le_mul_right ys.length (show packetFee ≤ moveFee by unfold moveFee;omega)
  refine ⟨t,m,z,_,((lifted read).seq (drain.seq run)).mono le_rfl (by omega),out,idx,ne,?_⟩
  rw [savedBlocks,finishFee,Nat.mul_add scale]
  rw [Nat.mul_add scale] at cost
  omega
