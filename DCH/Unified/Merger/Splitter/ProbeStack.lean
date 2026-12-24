module
public import DCH.Unified.Merger.Splitter.ProbeScalar
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter
open PointerMachine FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut
open scoped Classical
open OracleArray.ProbeTree ProtectedSearch
namespace Scalar

variable {v : Regs} {xs ys : NumList} {f g h : Rows} {x y : Word} {s : Mem}

theorem Pile.subset (a : Pile f x xs h) {b : ℕ} (m : b ∈ f) : b ∈ h := by
  induction a with
  | nil => exact m
  | cons _ _ _ _ ih => exact Finmap.mem_insert.mpr (.inr ih)

theorem Pile.insert (a : Pile f x xs h) {b : ℕ} (away : b ∉ h) (r : Record) :
    Pile (f.insert b r) x xs (h.insert b r) := by
  induction a with
  | nil => exact .nil
  | @cons p i xs g row n _ fresh val link ih =>
    have ne : b ≠ i := fun e => away (Finmap.mem_insert.mpr (.inl e))
    rw [Finmap.insert_insert_of_ne _ ne.symm]
    exact .cons (ih (fun m => away (Finmap.mem_insert.mpr (.inr m))))
      (fun m => (Finmap.mem_insert.mp m).elim ne.symm fresh) val link

theorem Pile.swap (a : Pile f x xs g) (b : Pile g y ys h) :
    ∃ k, Pile f y ys k ∧ Pile k x xs h := by
  induction b with
  | nil => exact ⟨_,.nil,a⟩
  | @cons p i ys g row n _ fresh val link ih =>
    obtain ⟨k,low,high⟩ := ih
    exact ⟨_,.cons low (fun m => fresh (high.subset m)) val link,high.insert fresh row⟩

def top (b : Bool) : Fin 32 := if b then 24 else 25

def On (b : Bool) (f : Rows) (s : Mem) (xs ys : NumList) :=
  ∃ g, Pile f (s.reg (top (!b))) ys g ∧ Pile g (s.reg (top b)) xs s.heap

theorem side {b : Bool} : Enc f s v (if b then xs else ys) (if b then ys else xs) ↔
    (∀ i, s.reg (port i) = .scalar (v i)) ∧ s.reg 26 = .nil ∧ On b f s xs ys := by
  cases b
  · constructor
    · rintro ⟨n,e,_,p,q⟩
      exact ⟨n,e,p.swap q⟩
    · rintro ⟨n,e,_,p,q⟩
      exact ⟨n,e,p.swap q⟩
  · exact ⟨fun a => ⟨a.num,a.nil,a.piles⟩,fun a => ⟨a.1,a.2.1,a.2.2⟩⟩

def push (b : Bool) (i : Idx) : Micro :=
  .seqList [.alloc 27,.write 27 0 (port i),.write 27 1 (top b),.copy 27 (top b)]

def pop (b : Bool) (i : Idx) : Micro :=
  .seqList [.read (top b) 0 (port i),.read (top b) 1 27,.free (top b),.copy 27 (top b)]

theorem push_sound (b : Bool) (i : Idx) (v : Regs) (xs ys : NumList) :
    Sim ((push b i).toRoutine 26) v v (if b then xs else ys) (if b then ys else xs)
      (if b then v i::xs else ys) (if b then ys else v i::xs) 7 := by
  intro s f enc
  obtain ⟨num,nil,g,low,high⟩ := side.mp enc
  let a := s.heap.keys.sup Nat.succ
  let r : Record := Function.update (Function.update (fun _ => Word.nil) 0 (.scalar (v i))) 1 (s.reg (top b))
  let t : Mem := ⟨Function.update (Function.update s.reg 27 (.ptr a)) (top b) (.ptr a),s.heap.insert a r⟩
  have hi := port_lt i
  have htop : 24 ≤ (top b).val ∧ (top b).val ≤ 25 := by cases b <;> decide
  have ex : (push b i).exec s = some t := by
    simp [push,Step.seqList,Step.exec,Store.put,t,r,a,Function.update_of_ne (show port i ≠ 27 by omega),
      Function.update_of_ne (show top b ≠ 27 by omega),num]
  refine ⟨t,((Step.sound _ _ ex).1).mono le_rfl (by change s.size + 1 ≤ _;omega),side.mpr ?_⟩
  refine ⟨?_,?_,g,?_,?_⟩
  · intro j
    have := port_lt j
    simp [t,Function.update_of_ne (show port j ≠ top b by omega),
      Function.update_of_ne (show port j ≠ 27 by omega),num]
  · cases b <;> simp +decide [t,top,nil]
  · cases b <;> simpa +decide [t,top] using low
  · simp only [t,Function.update_self]
    exact .cons high (fresh_notMem_heap _) (by simp +decide [r]) (by simp [r])

theorem pop_sound (b : Bool) (i : Idx) (v : Regs) (n : ℕ) (xs ys : NumList) :
    Sim ((pop b i).toRoutine 26) v (Function.update v i n)
      (if b then n::xs else ys) (if b then ys else n::xs)
      (if b then xs else ys) (if b then ys else xs) 7 := by
  intro s f enc
  obtain ⟨num,nil,g,low,high⟩ := side.mp enc
  generalize ht : s.reg (top b) = z at high
  generalize hh : s.heap = H at high
  cases high with
  | @cons p a _ k r _ tail fresh val link =>
    let t : Mem := ⟨Function.update (Function.update (Function.update s.reg (port i) (.scalar n)) 27 p)
      (top b) p,k⟩
    have hi := port_lt i
    have htop : 24 ≤ (top b).val ∧ (top b).val ≤ 25 := by cases b <;> decide
    have erase : (k.insert a r).erase a = k := by
      apply Finmap.ext_lookup
      intro j
      by_cases e : j = a
      · subst j;rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr fresh]
      rw [Finmap.lookup_erase_ne e,Finmap.lookup_insert_of_ne _ e]
    have ex : (pop b i).exec s = some t := by
      simp [pop,Step.seqList,Step.exec,Store.put,t,ht,hh,val,link,erase,
        Function.update_of_ne (show top b ≠ port i by omega),
        Function.update_of_ne (show top b ≠ 27 by omega),Finmap.mem_insert]
    refine ⟨t,((Step.sound _ _ ex).1).mono le_rfl (by change s.size + 0 ≤ _;omega),side.mpr ?_⟩
    refine ⟨?_,?_,g,?_,?_⟩
    · intro j
      have := port_lt j
      simp only [t,Function.update_of_ne (show port j ≠ top b by omega),
        Function.update_of_ne (show port j ≠ 27 by omega)]
      by_cases e : j = i
      · subst j; simp
      have ne : port j ≠ port i := fun eq => e (Fin.ext (congrArg (Fin.val (n:=32)) eq))
      simp [Function.update_of_ne ne,Function.update_of_ne e,num]
    · cases b <;> simp +decide [t,top,nil,Function.update_of_ne (show (26 : Fin 32) ≠ port i by omega)]
    · cases b <;> simpa +decide [t,top,Function.update_of_ne (show (24 : Fin 32) ≠ port i by omega),
        Function.update_of_ne (show (25 : Fin 32) ≠ port i by omega)] using low
    · simpa [t] using tail

theorem pile_test (b : Bool) (h : Enc f s v (if b then xs else ys) (if b then ys else xs)) :
    s.reg (top b) = s.reg 26 ↔ xs = [] := by
  obtain ⟨_,nil,_,_,high⟩ := side.mp h
  rw [nil]
  generalize ht : s.reg (top b) = z at high ⊢
  generalize hh : s.heap = H at high
  cases high <;> simp

end Scalar
end DCH.Unified.Merger.Splitter
