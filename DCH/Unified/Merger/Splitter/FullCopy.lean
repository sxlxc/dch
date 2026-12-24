module
public import DCH.Unified.Merger.Splitter.FullPair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.Full
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut ClosedTree
open CertRefine hiding Program
open FingerTree24SplitJoin (Rep C_pot_join C_split)
open scoped Classical

def copyRight := protect extendRightRoutine preserve
def flipCode := liftCode (flipStep.toRoutine 27)
def copyLeft := seq (protect extendLeftRoutine preserve) flipCode
def chooseCopy := branch 15 10 copyLeft (seq flipCode copyRight)

variable {s : Mem} {xs ys : List Item} {p q i : ℕ} {a b f : Rows} {m : Item}

theorem copyRight_runs (u : Pair s xs ys p q a b f) (r : pivot s m)
    (flag : s.reg 29 = .scalar 1) (lt : ∀ x ∈ xs, x.key < m.key) :
    ∃ t z w, Run copyRight s t w (f.keys.card+2*(xs.length+ys.length)+3) ∧
      Output t (values xs ++ [(m.key,m.payload)]) (values ys) m f z ∧
      w+z ≤ scale*(p+q)+insertFee+32 := by
  obtain ⟨t,j,k,h,w,run,o,_,fee⟩ := extendRightRoutine_runs u.main r.1 r.2 lt
  obtain ⟨v,go,pair,pr,_,fl,_⟩ := retain run o u.side u.dis r
  have cost : w+scale*k ≤ scale*p+insertFee := scaled fee
  have := u.side.card
  refine ⟨v,scale*(k+q),_,go.mono le_rfl (by rw [rows_union_card u.dis];omega),?_,?_⟩
  · simpa [values] using pair.out pr (fl.trans flag)
  · simp only [Nat.mul_add];omega

theorem copyLeft_runs (u : Pair s ys xs q p b a f) (r : pivot s m)
    (n : s.reg 10 = num xs.length) (flag : s.reg 29 = .scalar 1) (lt : ∀ y ∈ ys, m.key < y.key) :
    ∃ t z w, Run copyLeft s t w (f.keys.card+2*(xs.length+ys.length)+3) ∧
      Output t (values xs) ((m.key,m.payload)::values ys) m f z ∧
      w+z ≤ scale*(p+q)+insertFee+56 := by
  obtain ⟨t,j,k,h,w,run,o,_,fee⟩ := extendLeftRoutine_runs u.main r.1 r.2 lt
  obtain ⟨v,go,pair,pr,cnt,fl,_⟩ := retain run o u.side u.dis r
  obtain ⟨z,flip,eq⟩ := flip_runs v
  have out := (pair.flip (cnt.trans n) eq).1.out (eq.pivot pr)
    ((eq.keep 29 (by decide)).trans (fl.trans flag))
  have cost : w+scale*k ≤ scale*q+insertFee := scaled fee
  have := u.side.card
  have sz := pair.size
  rw [List.length_cons] at sz
  refine ⟨z,_,_,(go.seq (lifted flip)).mono le_rfl (by rw [rows_union_card u.dis];omega),out,?_⟩
  simp only [Nat.mul_add];omega

theorem choose_runs {es : Entries} (u : Pair s ys xs q p b a f) (r : pivot s m)
    (n : s.reg 10 = num xs.length) (flag : s.reg 29 = .scalar 1) (idx : s.reg 15 = num i)
    (pos : i = xs.length ∨ i = xs.length+1) (lo : 0 < i)
    (eq : values xs ++ values ys = es) (at_ : es[i-1]? = some (m.key,m.payload))
    (ord : (es.map Prod.fst).Pairwise (· < ·)) :
    ∃ t z w, Run chooseCopy s t w (f.keys.card+2*es.length+3) ∧
      Output t (es.take i) (es.drop (i-1)) m f z ∧ w+z ≤ scale*(p+q)+insertFee+57 := by
  subst es
  have len : (values xs).length = xs.length := by simp [values]
  have size := u.size
  rw [List.length_append,len,show (values ys).length = ys.length from by simp [values]]
  rw [List.map_append,List.pairwise_append] at ord
  rcases pos with rfl|rfl
  · have mem : (m.key,m.payload) ∈ values xs := by
      rw [List.getElem?_append_left (by omega)] at at_
      exact List.mem_of_getElem? at_
    have lt : ∀ y ∈ ys, m.key < y.key := fun y hy =>
      ord.2.2 _ (List.mem_map_of_mem mem) _ (List.mem_map_of_mem (List.mem_map_of_mem hy))
    obtain ⟨t,z,w,run,out,cost⟩ := copyLeft_runs u r n flag lt
    have suf : (values xs).drop (xs.length-1) = [(m.key,m.payload)] := by
      rw [List.getElem?_append_left (by omega)] at at_
      obtain ⟨h,e⟩ := List.getElem?_eq_some_iff.mp at_
      rw [List.drop_eq_getElem_cons h,e,List.drop_eq_nil_of_le (by omega)]
    exact ⟨t,z,_,(Run.yes (idx.trans n.symm) run).mono le_rfl (by omega),by
      rw [List.take_append_of_le_length (by omega),List.take_of_length_le (by omega),
        List.drop_append_of_le_length (by omega),suf,List.singleton_append];exact out,by omega⟩
  · rw [Nat.add_sub_cancel,List.getElem?_append_right len.le,←len,Nat.sub_self,
      ←List.head?_eq_getElem?] at at_
    have mem := List.mem_of_mem_head? at_
    have lt : ∀ x ∈ xs, x.key < m.key := fun x hx =>
      ord.2.2 _ (List.mem_map_of_mem (List.mem_map_of_mem hx)) _ (List.mem_map_of_mem mem)
    obtain ⟨v,flip,k⟩ := flip_runs s
    obtain ⟨t,z,w,run,out,cost⟩ := copyRight_runs (u.flip n k).1 (k.pivot r)
      ((k.keep 29 (by decide)).trans flag) lt
    have ne : s.reg 15 ≠ s.reg 10 := by simp [idx,n,num]
    refine ⟨t,z,_,(Run.no ne ((lifted flip).seq run)).mono le_rfl (by omega),?_,by omega⟩
    rw [Nat.add_sub_cancel,←len,List.drop_left,List.take_append,List.take_of_length_le (by omega),
      Nat.add_sub_cancel_left,List.take_one,at_]
    exact out

end DCH.Unified.Merger.Splitter.Full
