module
public import DCH.Unified.Merger.TieBookWrapper.Unlink
public import DCH.Unified.Merger.TieBookWrapper.Interface
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

variable {v z : Data} {S : Set Point} {name : Name} {h : Heap} {w : Word}
  {i : ℕ} {p : Point} {xs : Entries} {n b : Option ℕ}

theorem setNext (v : Data) (p : Point) (n n' b : Option ℕ) :
    Function.update (cell v p n b) 3 (optPtr n') = cell v p n' b := by
  funext j; fin_cases j <;> rfl

theorem setPrev (v : Data) (p : Point) (n b b' : Option ℕ) :
    Function.update (cell v p n b) 2 (optPtr b') = cell v p n b' := by
  funext j; fin_cases j <;> rfl

theorem Book.congr (a : Book v S name h w) (same : ∀ q ∈ S, z q = v q) :
    Book z S name h w := by
  obtain ⟨xs,d,hw,m⟩ := a
  obtain ⟨r,nd,k,l⟩ := DLL_iff.mp d
  refine ⟨xs,DLL_iff.mpr ⟨r,nd,k,?_⟩,hw,m⟩
  intro j hj
  have e := same xs[j].2 ((m _ _).mp (List.getElem_mem hj)).1
  rw [l j hj]; simp only [cell,e]

theorem Book.keys (a : Book v S name h w) : i ∈ h.keys ↔ ∃ q ∈ S, name q = i := by
  obtain ⟨xs,d,_,m⟩ := a
  rw [d.keys_eq.1,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨⟨j,q⟩,inX,rfl⟩
    exact ⟨q,((m _ _).mp inX).1,((m _ _).mp inX).2.symm⟩
  rintro ⟨q,mq,rfl⟩
  exact ⟨_,(m _ _).mpr ⟨mq,rfl⟩,rfl⟩

theorem Book.read (a : Book v S name h w) (mp : p ∈ S) :
    ∃ n b, h.lookup (name p) = some (cell v p n b) := by
  obtain ⟨xs,d,_,m⟩ := a
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem ((m (name p) p).mpr ⟨mp,rfl⟩)
  have l := d.lookup_at hj
  rw [e] at l
  exact ⟨_,_,l⟩

theorem Book.redirect (a : Book v S name h w) (mp : p ∈ S)
    (lk : h.lookup (name p) = some (cell v p n b))
    (same : ∀ q ∈ S, q ≠ p → z q = v q) :
    Book z S name (h.insert (name p) (cell z p n b)) w := by
  obtain ⟨xs,d,hw,m⟩ := a
  refine ⟨xs,d.update_point ((m _ _).mpr ⟨mp,rfl⟩) lk ?_ ?_,hw,m⟩
  · rintro ⟨j,q⟩ mem ne n' b'
    obtain ⟨mq,rfl⟩ := (m _ _).mp mem
    simp only [cell,same q mq (fun e => ne (congrArg name e))]
  intro n' b' eq
  have a : optPtr n' = optPtr n := congrFun eq 3
  have c : optPtr b' = optPtr b := congrFun eq 2
  simp only [cell,a,c]

theorem Book.headMem (a : Book v S name h (optPtr n)) : ∀ j, n = some j → j ∈ h := by
  obtain ⟨xs,d,e,_⟩ := a
  intro j eq
  rw [eq] at e
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have t : j = x.1 := Word.ptr.inj e
    rw [t,← Finmap.mem_keys,d.keys_eq.1]; simp

theorem Book.headOpt (a : Book v S name h w) : ∃ n, w = optPtr n := by
  obtain ⟨_,_,e,_⟩ := a
  exact ⟨_,e⟩

theorem Book.push (a : Book v S name h (optPtr n)) (fresh : i ∉ h) (new : p ∉ S) :
    Book v (insert p S) (Function.update name p i)
      ((updField h n 2 (.ptr i)).insert i (cell v p n none)) (.ptr i) := by
  obtain ⟨xs,d,hw,m⟩ := a
  have eq : n = hd xs := by cases n <;> cases e : hd xs <;> simp [e,optPtr] at hw ⊢; exact hw
  subst n
  have prev : DLL (cell v) (updField h (hd xs) 2 (.ptr i)) (some i) (hd xs) xs := by
    cases xs with
    | nil => exact ⟨rfl,d.2⟩
    | cons x ys =>
      obtain ⟨_,g,fr,rfl,tl⟩ := d
      refine ⟨rfl,g,fr,?_,tl⟩
      change updField _ (some x.1) 2 (optPtr (some i)) = _
      simp only [updField,Finmap.lookup_insert,setPrev,Finmap.insert_insert]
  refine ⟨(i,p)::xs,⟨rfl,_,by rw [← Finmap.mem_keys,updField_keys];exact fresh,rfl,prev⟩,rfl,?_⟩
  intro j q
  by_cases e : q = p
  · subst q; simp [m,new]
  simp [m,e,Function.update_of_ne]

theorem Book.spine (a : Book v S name h w) :
    ∃ ids, h.keys = ids.toFinset ∧ ids.Nodup ∧ Spine 3 h w ids := by
  obtain ⟨xs,d,rfl,-⟩ := a
  refine ⟨_,d.keys_eq.1,d.keys_eq.2,?_⟩
  suffices ∀ {b : Option ℕ}, DLL (cell v) h b (hd xs) xs →
      Spine 3 h (optPtr (hd xs)) (xs.map Prod.fst) from this d
  clear d
  induction xs generalizing h with
  | nil => intro _ _; rfl
  | cons x ys ih =>
    rintro b ⟨_,g,fr,rfl,tl⟩
    refine ⟨rfl,_,Finmap.lookup_insert _,(ih tl).mono ?_⟩
    intro j mj
    exact Finmap.lookup_insert_of_ne _ (fun e => fr (Finmap.mem_keys.mp
      (tl.keys_eq.1 ▸ List.mem_toFinset.mpr (e ▸ mj))))

end DCH.Unified.Merger.TieBookWrapper
