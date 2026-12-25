module

public import DCH.Opaque.Allocate
public import DCH.Opaque.Release
import Mathlib.Tactic

/-! Interpretation of the instructions that modify registers or the heap.
Both parts of a word are fetched before any destination is overwritten. -/
@[expose] public section
noncomputable section
namespace DCH.Opaque
open PointerMachine HeapFrame
variable {R F : Type} [Fintype R] [Fintype F] [DecidableEq R] [DecidableEq F]
  {p : Phys R F} {s : Mem R F} {e : Names}

def stage (p : Phys R F) (e : Names) (w : Word) : Phys R F :=
  (p.put (.tmp 13) (word e w)).put (.tmp 14) (shadow e w)

omit [DecidableEq F] in
theorem Rep.stage (h : Rep s e p) (w : Word) : Rep s e (Opaque.stage p e w) :=
  (h.tmp (i:=13) (by decide) _).tmp (by decide) _

theorem Rep.staged (h : Rep s e p) (d : R) (w : Word)
    (ok : ∀ i, w = .ptr i → i ∈ support s) :
    (Opaque.assign d).WP (Opaque.stage p e w) (fun q => Rep (s.put d w) e q) :=
  ((h.stage w).assign (w:=w) (by simp [Opaque.stage,Mem.put])
    (by simp [Opaque.stage,Mem.put]) ok d).mono (fun _ z => z.1)

def move (x : R) (k : Code R F) : Code R F :=
  .seq (.copy (.val x) (.tmp 13)) (.seq (.copy (.tag x) (.tmp 14)) k)

theorem Rep.move (h : Rep s e p) (x : R) (k : Code R F) {post : Phys R F → Prop}
    (done : k.WP (Opaque.stage p e (s.reg x)) post) : (Opaque.move x k).WP p post := by
  simpa [Opaque.move, Block.WP, Opaque.stage, Mem.put, h.contents.val, h.contents.tag] using done

omit [DecidableEq R] [DecidableEq F] in
theorem reg_support (s : Mem R F) (x : R) (i : ℕ) (eq : s.reg x = .ptr i) : i ∈ support s :=
  mem_support.mpr (lt_of_lt_of_le (by simp [eq]) (reg_le_refs s x i))

def compute (op : Arithmetic) (x y d : R) : Code R F :=
  .seq (.arith op (.val x) (.val y) (.tmp 13)) (.seq (.clear (.tmp 14)) (assign d))

theorem Rep.compute (h : Rep s e p) (op : Arithmetic) {x y a b}
    (hx : s.reg x = .scalar a) (hy : s.reg y = .scalar b) (d : R) :
    (Opaque.compute op x y d).WP p (fun q => Rep (s.put d (.scalar (op.eval a b))) e q) := by
  refine ⟨a,b,?_,?_,h.staged d (.scalar (op.eval a b)) (by simp)⟩
  · rw [h.contents.val,hx]; rfl
  · rw [h.contents.val,hy]; rfl

def load (r : R) (f : F) (d : R) : Code R F :=
  .seq (.read (.val r) (.val f) (.tmp 13))
    (.seq (.read (.val r) (.tag f) (.tmp 14)) (assign d))

theorem Rep.load (h : Rep s e p) {r a row} (ptr : s.reg r = .ptr a)
    (rd : s.heap.lookup a = some row) (f : F) (d : R) :
    (Opaque.load r f d).WP p (fun q => Rep (s.put d (row f)) e q) := by
  have mem := live_sub s (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
  have addr : p.reg (.val r) = .ptr (e a) := by rw [h.contents.val,ptr]; rfl
  have ok (i) (eq : row f = .ptr i) : i ∈ support s :=
    mem_support.mpr (lt_of_lt_of_le (by simp [eq]) (field_le_refs (s:=s) rd f i))
  rw [Opaque.load,Block.WP]
  apply wp_read addr (h.book.heap _ mem)
  rw [h.contents.data a mem,show cell s a f = row f by simp [cell,rd],Block.WP]
  let u := p.put (.tmp 13) (word e (row f))
  apply wp_read (show u.reg (.val r) = .ptr (e a) by simp [u,Mem.put,addr])
    (show e a ∈ u.heap.keys from h.book.heap _ mem)
  simp only [u,get_put,h.contents.tags a mem,show cell s a f = row f by simp [cell,rd]]
  exact h.staged d _ ok

theorem Rep.save (h : Rep s e p) {r a row} (ptr : s.reg r = .ptr a)
    (rd : s.heap.lookup a = some row) (f : F) (x : R) :
    (Opaque.move x (Opaque.store r f)).WP p (fun q =>
      Rep {s with heap := s.heap.insert a (Function.update row f (s.reg x))} e q) := by
  apply h.move
  exact (h.stage _).store ptr rd (by simp [Opaque.stage,Mem.put])
    (by simp [Opaque.stage,Mem.put]) (reg_support s x) f

def allocate (d : R) : Code R F :=
  .seq reserve <| .seq (.copy (.tmp 4) (.tmp 13)) <|
    .seq (.copy (.tmp 4) (.tmp 14)) (assign d)

theorem Rep.allocate (h : Rep s e p) (d : R) :
    (Opaque.allocate d).WP p (fun q => ∃ g,
      Rep ((Reserve.allocated s).put d (.ptr (Reserve.address s))) g q) := by
  rw [Opaque.allocate,Block.WP]
  apply h.reserve.mono
  rintro u ⟨g,rep,addr⟩
  have ok (i) (eq : Word.ptr (Reserve.address s) = .ptr i) : i ∈ support (Reserve.allocated s) := by
    cases eq
    apply live_sub
    rw [Reserve.keys]; exact Finset.mem_insert_self ..
  have run := (rep.staged d _ ok).mono
    (post':=fun q => ∃ g, Rep ((Reserve.allocated s).put d (.ptr (Reserve.address s))) g q)
    (fun _ z => ⟨g,z⟩)
  simpa [Block.WP,Opaque.stage,Mem.put,addr,word,shadow,Reserve.address] using run

end DCH.Opaque
