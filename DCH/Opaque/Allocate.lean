module

public import DCH.Opaque.Adjust
public import DCH.Opaque.Links
import DCH.Machine.InterleavedHeap
import Mathlib.Tactic

/-! Virtual allocation on arbitrary physical addresses. The new virtual
identifier is one beyond the last live identifier, or zero on an empty heap.
Only the successor of that last live slot in the full list can hold the new
identifier. If present, this slot still has outstanding references and must
be reused. Otherwise we obtain any fresh physical cell and splice it in. -/

@[expose] public section
noncomputable section
namespace DCH.Opaque
open PointerMachine HeapFrame
variable {R F : Type}

namespace Reserve

def address (s : Mem R F) := s.heap.keys.sup Nat.succ

def allocated (s : Mem R F) : Mem R F :=
  {s with heap := s.heap.insert (address s) (fun _ => .nil)}

theorem free (s : Mem R F) : address s ∉ s.heap.keys :=
  fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) h)

theorem keys (s : Mem R F) : (allocated s).heap.keys = insert (address s) s.heap.keys := by
  ext; simp [allocated, Finmap.mem_keys]

/-- Compute the virtual identifier in register 9 and its predecessor in register 5. -/
def findId : Code R F :=
  .seq (.copy (.tmp (last true)) (.tmp 5)) <|
  .seq (.clear (.tmp 8)) <|
  .eq (.tmp 5) (.tmp 8) (.const 0 (.tmp 9)) <|
  .seq (.read (.tmp 5) (.meta 4) (.tmp 9)) <|
  .seq (.const 1 (.tmp 10)) (.arith .add (.tmp 9) (.tmp 10) (.tmp 9))

def create : Code R F :=
  .seq (.const 0 (.tmp 10)) <|
  .seq (.alloc (.tmp 4)) <|
  .seq (.write (.tmp 4) (.meta 4) (.tmp 9)) <|
  .seq (.write (.tmp 4) (.meta 5) (.tmp 10)) (link false)

def choose : Code R F :=
  .seq (candidate false) <|
  .eq (.tmp 4) (.tmp 8) create <|
  .seq (.read (.tmp 4) (.meta 4) (.tmp 10)) <|
  .eq (.tmp 10) (.tmp 9) .skip create

def activate : Code R F := .seq (link true) (changeCount 4 .add)

variable [Fintype R] [Fintype F] {s : Mem R F} {e : Names} {p q : Phys R F}

theorem slots (s : Mem R F) : support (allocated s) = insert (address s) (support s) := by
  ext i
  by_cases eq : i = address s
  · subst i; simp [allocated, refs_insert (free s)]
  · simp [allocated, refs_insert (free s), eq, Ne.symm eq]

/-- The slot exists in the full list. It has yet to acquire its live reference. -/
structure Ready (s : Mem R F) (e : Names) (p : Phys R F) : Prop where
  book : Book s.heap.keys (insert (address s) (support s)) (refs s) e p
  content : Contents s (insert (address s) (support s)) e p
  ptr : p.reg (.tmp 4) = .ptr (e (address s))
  pred : p.reg (.tmp 5) = endPtr s.heap.keys e

variable [DecidableEq R] [DecidableEq F]

theorem findId_wp (h : Rep s e p) : findId.WP p (fun q =>
    Rep s e q ∧ q.reg (.tmp 5) = endPtr s.heap.keys e ∧ q.reg (.tmp 9) = .scalar (address s)) := by
  let q := (p.put (.tmp 5) (p.reg (.tmp (last true)))).put (.tmp 8) .nil
  have rep : Rep s e q := (h.tmp (i:=5) (by decide) _).tmp (i:=8) (by decide) _
  have pred : q.reg (.tmp 5) = endPtr s.heap.keys e := by simp [q, Mem.put, h.book.live.last]
  have nil : q.reg (.tmp 8) = .nil := by simp [q, Mem.put]
  unfold findId
  rw [Block.WP, Block.WP, Block.WP, Block.WP, Block.WP]
  change (if q.reg (.tmp 5) = q.reg (.tmp 8) then _ else _)
  rcases s.heap.keys.eq_empty_or_nonempty with empty | live
  · rw [ite_eq_left (by rw [pred,nil,empty,endPtr_empty])]
    refine ⟨rep.tmp (i:=9) (by decide) _, ?_, ?_⟩
    · simp [Mem.put,h.book.live.last]
    · simp [Mem.put,address,empty]
  obtain ⟨i,hi,id,addr⟩ := endPtr_some e live
  have r := pred.trans addr
  have key := live_sub s hi
  rw [ite_eq_right (by rw [r,nil]; simp), Block.WP]
  apply wp_read r (rep.book.heap _ key)
  rw [rep.book.id _ key, Block.WP, Block.WP, Block.WP]
  refine ⟨i,1,by simp [Mem.put],by simp [Mem.put],?_,?_,?_⟩
  · exact ((rep.tmp (i:=9) (by decide) _).tmp (i:=10) (by decide) _).tmp (i:=9) (by decide) _
  · simp [Mem.put,pred]
  · simp [Mem.put,Arithmetic.eval,address,← id]

omit [DecidableEq R] [DecidableEq F] in
private theorem link_ready (h : Rep s e p) {b} (fresh : b ∉ p.heap.keys) (unused : address s ∉ support s)
    (hk : q.heap.keys = insert b p.heap.keys)
    (reg : ∀ r, r ≠ .tmp 4 → q.reg r = p.reg r)
    (kept : ∀ i ∈ support s, ∀ f, get q (e i) f = get p (e i) f)
    (id : get q b (.meta 4) = .scalar (address s))
    (count : get q b (.meta 5) = .scalar 0)
    (blank : ∀ f, get q b (.val f) = .nil ∧ get q b (.tag f) = .nil) :
    let g := extend e (address s) b
    q.heap.keys = (insert (address s) (support s)).image g ∧
    Links false (support s) g q ∧ Links true s.heap.keys g q ∧
    Contents s (insert (address s) (support s)) g q ∧
    (∀ i ∈ insert (address s) (support s), get q (g i) (.meta 4) = .scalar i) ∧
    (∀ i ∈ insert (address s) (support s), get q (g i) (.meta 5) = .scalar (refs s i)) := by
  let g := extend e (address s) b
  have eq : g (address s) = b := extend_new ..
  have same (i) (hi : i ∈ support s) : g i = e i := extend_same _
    (fun e => unused (e ▸ hi)) (fun he => fresh (he ▸ h.book.heap _ hi))
  have live (i) (hi : i ∈ s.heap.keys) := same _ (live_sub s hi)
  have old := h.contents.rename same
  have cellNil (f : F) : cell s (address s) f = .nil := by
    simp [cell, Finmap.lookup_eq_none.mpr (mt Finmap.mem_keys.mpr (free s))]
  dsimp only
  refine ⟨?_, h.book.all.congr same (reg _ (by simp [first])) (reg _ (by simp [last]))
    (fun _ hi => kept _ hi _) (fun _ hi => kept _ hi _),
    h.book.live.congr live (reg _ (by simp [first])) (reg _ (by simp [last]))
    (fun _ hi => kept _ (live_sub s hi) _) (fun _ hi => kept _ (live_sub s hi) _),
    ⟨fun _ => (reg _ (by simp)).trans (old.val _), fun _ => (reg _ (by simp)).trans (old.tag _),
      ?_,?_⟩,?_,?_⟩
  · rw [hk, h.book.keys, Finset.image_insert, eq, Finset.image_congr same]
  · intro i hi f
    rcases Finset.mem_insert.mp hi with rfl | m
    · rw [eq,cellNil]; exact (blank f).1
    · rw [← old.data i m f, same _ m, kept _ m]
  · intro i hi f
    rcases Finset.mem_insert.mp hi with rfl | m
    · rw [eq,cellNil]; exact (blank f).2
    · rw [← old.tags i m f, same _ m, kept _ m]
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | m
    · rw [eq,id]
    · rw [same _ m, kept _ m, h.book.id _ m]
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | m
    · have zero : refs s (address s) = 0 := Nat.eq_zero_of_not_pos (mt mem_support.mpr unused)
      rw [eq, count, zero, Nat.cast_zero]
    · rw [same _ m, kept _ m, h.book.count _ m]

private theorem link_new (h : Rep s e p) {b} (fresh : b ∉ p.heap.keys) (unused : address s ∉ support s)
    (pred : p.reg (.tmp 5) = endPtr s.heap.keys e)
    (hk : q.heap.keys = insert b p.heap.keys)
    (reg : ∀ r, r ≠ .tmp 4 → q.reg r = p.reg r)
    (addr : q.reg (.tmp 4) = .ptr b)
    (kept : ∀ i ∈ support s, ∀ f, get q (e i) f = get p (e i) f)
    (id : get q b (.meta 4) = .scalar (address s))
    (count : get q b (.meta 5) = .scalar 0)
    (blank : ∀ f, get q b (.val f) = .nil ∧ get q b (.tag f) = .nil) :
    (link false).WP q (fun t => ∃ g, Ready s g t) := by
  let g := extend e (address s) b
  obtain ⟨keys,all,live,content,ids,counts⟩ :=
    link_ready h fresh unused hk reg kept id count blank
  have heap : InHeap (support s) g q := by
    intro i hi
    rw [keys]
    exact Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hi)
  have new : g (address s) ∈ q.heap.keys := by
    rw [keys]
    exact Finset.mem_image_of_mem _ (Finset.mem_insert_self ..)
  have a : q.reg (.tmp 4) = .ptr (g (address s)) := by rw [addr]; simp [g,extend_new]
  have l : q.reg (.tmp 5) = endPtr s.heap.keys g := by
    rw [reg _ (by simp), pred, ← live.last, reg _ (by simp [last]), h.book.live.last]
  apply (all.link heap (live_sub s) rfl unused new a l).mono
  rintro t ⟨list,unch⟩
  refine ⟨g, ⟨unch.keys.trans keys, list, live.unchanged unch (by decide), ?_, ?_⟩,
    content.unchanged unch, ?_, ?_⟩
  · intro i hi
    exact (unch.fields _ _ (by simp [prev]) (by simp [next])).trans (ids i hi)
  · intro i hi
    exact (unch.fields _ _ (by simp [prev]) (by simp [next])).trans (counts i hi)
  · exact (unch.regs _ (by simp [first]) (by simp [last]) (by simp) (by simp) (by simp)).trans a
  · exact (unch.regs _ (by simp [first]) (by simp [last]) (by simp) (by simp) (by simp)).trans l

private theorem create_wp (h : Rep s e p) (unused : address s ∉ support s)
    (pred : p.reg (.tmp 5) = endPtr s.heap.keys e) (id : p.reg (.tmp 9) = .scalar (address s)) :
    create.WP p (fun t => ∃ g, Ready s g t) := by
  let r := p.put (.tmp 10) (.scalar 0)
  have rep : Rep s e r := h.tmp (i:=10) (by decide) _
  have pr : r.reg (.tmp 5) = endPtr s.heap.keys e := by simp [r,Mem.put,pred]
  rw [create, Block.WP, Block.WP, Block.WP, Block.WP]
  intro b hb
  let m := {r.put (.tmp 4) (.ptr b) with heap := r.heap.insert b (fun _ => Word.nil)}
  have addr : m.reg (.tmp 4) = .ptr b := by simp [m,Mem.put]
  have keys : m.heap.keys = insert b r.heap.keys := by ext; simp [m,Finmap.mem_keys]
  have live : b ∈ m.heap.keys := by rw [keys]; simp
  have v : m.reg (.tmp 9) = .scalar (address s) := by simp [m,r,Mem.put,id]
  have zero : m.reg (.tmp 10) = .scalar 0 := by simp [m,r,Mem.put]
  rw [Block.WP]
  apply wp_write addr live
  rw [v, Block.WP]
  let m' := edit m b (.meta 4) (.scalar (address s))
  have live' : b ∈ m'.heap.keys := by rw [show m'.heap.keys = _ from edit_keys live _ _]; exact live
  apply wp_write (p:=m') (r:=.tmp 4) (a:=b) (by exact addr) live'
  rw [edit_reg, zero]
  apply link_new rep (b:=b) hb unused pr
  · rw [edit_keys live', edit_keys live, keys]
  · intro i hi
    exact Function.update_of_ne hi ..
  · exact addr
  · intro i hi f
    have ne : e i ≠ b := fun eq => hb (eq ▸ rep.book.heap _ hi)
    simp [m', ne]
    simp [m, get, Finmap.lookup_insert_of_ne _ ne]
  · simp [m']
  · simp
  · intro f
    simp [m',m,get_edit]
    simp [get]

private theorem choose_wp (h : Rep s e p) (pred : p.reg (.tmp 5) = endPtr s.heap.keys e)
    (id : p.reg (.tmp 9) = .scalar (address s)) :
    choose.WP p (fun t => ∃ g, Ready s g t) := by
  let v := candPtr s.heap.keys (support s) e
  let q := (p.put (.tmp 8) .nil).put (.tmp 4) v
  have rep : Rep s e q := (h.tmp (i:=8) (by decide) _).tmp (i:=4) (by decide) _
  have addr : q.reg (.tmp 4) = v := by simp [q,Mem.put]
  have nil : q.reg (.tmp 8) = .nil := by simp [q,Mem.put]
  have pr : q.reg (.tmp 5) = endPtr s.heap.keys e := by simp [q,Mem.put,pred]
  have target : q.reg (.tmp 9) = .scalar (address s) := by simp [q,Mem.put,id]
  have hit (mem : address s ∈ support s) : v = .ptr (e (address s)) :=
    candPtr_some e (live_sub s) rfl mem
  rw [choose, Block.WP]
  apply (h.book.all.candidate h.book.heap (live_sub s) pred).mono
  rintro t rfl
  rw [Block.WP, addr, nil]
  rcases candPtr_cases s.heap.keys (support s) e with none | ⟨a,mem,some_⟩
  · rw [ite_eq_left none]
    exact create_wp rep (fun m => by cases none.symm.trans (hit m)) pr target
  have ne : v ≠ .nil := fun he => by cases some_.symm.trans he
  rw [ite_eq_right ne, Block.WP]
  apply wp_read (addr.trans some_) (rep.book.heap a mem)
  rw [rep.book.id a mem, Block.WP]
  let r := q.put (.tmp 10) (.scalar a)
  have rep' : Rep s e r := rep.tmp (i:=10) (by decide) _
  have pr' : r.reg (.tmp 5) = endPtr s.heap.keys e := by simp [r,Mem.put,pr]
  have target' : r.reg (.tmp 9) = .scalar (address s) := by simp [r,Mem.put,target]
  have eq : r.reg (.tmp 10) = r.reg (.tmp 9) ↔ a = address s := by simp [r,Mem.put,target]
  by_cases same : a = address s
  · rw [ite_eq_left (eq.mpr same), Block.WP]
    have address_ : r.reg (.tmp 4) = .ptr (e (address s)) := by
      simp [r,Mem.put,addr,show v = _ from some_,same]
    refine ⟨e,?_,?_,address_,pr'⟩
    · rw [Finset.insert_eq_of_mem (same ▸ mem : address s ∈ support s)]
      exact rep'.book
    · rw [Finset.insert_eq_of_mem (same ▸ mem : address s ∈ support s)]
      exact rep'.contents
  · rw [ite_eq_right (mt eq.mp same)]
    exact create_wp rep' (fun m => same (e.injective (Word.ptr.inj (some_.symm.trans (hit m))))) pr' target'

private theorem activate_wp (h : Ready s e p) : activate.WP p (fun t =>
    Rep (allocated s) e t ∧ t.reg (.tmp 4) = .ptr (e (address s))) := by
  have heap : InHeap s.heap.keys e p :=
    fun i hi => h.book.heap i (Finset.mem_insert_of_mem (live_sub s hi))
  have new := h.book.heap _ (Finset.mem_insert_self (address s) (support s))
  rw [activate, Block.WP]
  apply (h.book.live.link heap (Finset.Subset.refl _) rfl (free s) new h.ptr h.pred).mono
  rintro q ⟨live,unch⟩
  have book : Book (allocated s).heap.keys (support (allocated s)) (refs s) e q := by
    rw [keys, slots]
    refine ⟨unch.keys.trans h.book.keys, h.book.all.unchanged unch (by decide), live, ?_, ?_⟩
    · intro i hi
      exact (unch.fields _ _ (by simp [prev]) (by simp [next])).trans (h.book.id i hi)
    · intro i hi
      exact (unch.fields _ _ (by simp [prev]) (by simp [next])).trans (h.book.count i hi)
  have content : Contents (allocated s) (support (allocated s)) e q := by
    rw [slots]
    exact (h.content.unchanged unch).insert (free s)
  have addr : q.reg (.tmp 4) = .ptr (e (address s)) :=
    (unch.regs _ (by simp [first]) (by simp [last]) (by simp) (by simp) (by simp)).trans h.ptr
  have mem : address s ∈ support (allocated s) := by rw [slots]; exact Finset.mem_insert_self ..
  have pending : Pending (allocated s) (support (allocated s)) (refs s) e q := ⟨book,content⟩
  apply (pending.changeCount (d:=refs (allocated s)) mem (r:=4) (by decide) addr .add
    (by simp [Arithmetic.eval, allocated, refs_insert (free s)])
    (by intro i ne; simp [allocated, refs_insert (free s), Ne.symm ne])).mono
  rintro t ⟨next,_,reg,_⟩
  exact ⟨⟨next.book,next.contents⟩,reg.trans addr⟩

end Reserve

open Reserve

def reserve : Code R F :=
  .seq findId (.seq choose activate)

theorem Rep.reserve [DecidableEq R] [DecidableEq F] [Fintype R] [Fintype F]
    {s : Mem R F} {e : Names} {p : Phys R F} (h : Rep s e p) :
    (Opaque.reserve (R:=R) (F:=F)).WP p (fun q => ∃ g,
      Rep {s with heap := s.heap.insert (s.heap.keys.sup Nat.succ) (fun _ => .nil)} g q ∧
      q.reg (.tmp 4) = .ptr (g (s.heap.keys.sup Nat.succ))) := by
  rw [Opaque.reserve,Block.WP]
  apply (findId_wp h).mono
  rintro q ⟨rep,pred,id⟩
  rw [Block.WP]
  apply (choose_wp rep pred id).mono
  rintro r ⟨g,ready⟩
  exact (activate_wp ready).mono (fun _ post => ⟨g,post⟩)

end DCH.Opaque
