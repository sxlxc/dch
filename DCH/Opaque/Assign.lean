module

public import DCH.Opaque.Drop
import Mathlib.Tactic

/-! Register and field assignment use the same reference-count protocol.
Temporaries 13 and 14 hold the value and pointer component to be stored. -/
@[expose] public section
noncomputable section
namespace DCH.Opaque
open PointerMachine HeapFrame

variable {R F : Type} [DecidableEq R] [DecidableEq F] [Fintype R] [Fintype F]
  {p : Phys R F} {s t : Mem R F} {e : Names} {w old : Word}

def account : Code R F := .seq increment decrement

theorem Pending.account (h : Pending t (support s) (refs s) e p)
    (before : p.reg (.tmp 4) = shadow e old) (after : p.reg (.tmp 9) = shadow e w)
    (ok : ∀ i, w = .ptr i → i ∈ support s)
    (eq : ∀ i, refs t i + hit old i = refs s i + hit w i) :
    (Opaque.account (R:=R) (F:=F)).WP p (fun q => Rep t e q ∧ IOEq p q) := by
  rw [Opaque.account,Block.WP]
  apply (h.increment (d:=fun i => refs s i + hit w i) after ok (fun _ => rfl)).mono
  rintro u ⟨v,io,reg⟩
  have pos (i) : i ∈ support s ↔ 0 < refs s i + hit w i := by
    refine ⟨fun hi => Nat.add_pos_left (mem_support.mp hi) _, fun hi => ?_⟩
    by_cases he : w = .ptr i
    · exact ok i he
    · simpa [hit,he] using hi
  apply (v.decrement (reg.trans before) pos eq).mono
  exact fun _ res => ⟨res.1,io.trans res.2⟩

def assign (d : R) : Code R F :=
  .seq (.copy (.tag d) (.tmp 4)) <|
  .seq (.copy (.tmp 14) (.tmp 9)) <|
  .seq (.copy (.tmp 13) (.val d)) <|
  .seq (.copy (.tmp 14) (.tag d)) account

theorem Rep.assign (h : Rep s e p) (val : p.reg (.tmp 13) = word e w)
    (tag : p.reg (.tmp 14) = shadow e w) (ok : ∀ i, w = .ptr i → i ∈ support s) (d : R) :
    (Opaque.assign d).WP p (fun q => Rep (s.put d w) e q ∧ IOEq p q) := by
  let r := (p.put (.tmp 4) (shadow e (s.reg d))).put (.tmp 9) (shadow e w)
  let u := (r.put (.val d) (word e w)).put (.tag d) (shadow e w)
  have v : Rep s e r := (h.tmp (i:=4) (by decide) _).tmp (by decide) _
  have b : Pending (s.put d w) (support s) (refs s) e u := by
    refine ⟨v.book.keep (q:=u) rfl ?_ (fun _ _ => rfl),v.contents.put d w⟩
    intro i _; simp [u, Mem.put]
  have run := b.account (old:=s.reg d) (by simp [u,r,Mem.put]) (by simp [u,r,Mem.put])
    ok (refs_reg s d w)
  have res := run.mono (post':=fun q => Rep (s.put d w) e q ∧ IOEq p q)
    (fun _ z => ⟨z.1,IOEq.trans (p:=p) (q:=u) (by intro i; simp [u,r,Mem.put]) z.2⟩)
  simpa [Opaque.assign,Block.WP,u,r,Mem.put,h.contents.tag,tag,val] using res

def store (r : R) (f : F) : Code R F :=
  .seq (.read (.val r) (.tag f) (.tmp 4)) <|
  .seq (.copy (.tmp 14) (.tmp 9)) <|
  .seq (.write (.val r) (.val f) (.tmp 13)) <|
  .seq (.write (.val r) (.tag f) (.tmp 14)) account

theorem Rep.store (h : Rep s e p) {r a row} (ptr : s.reg r = .ptr a)
    (rd : s.heap.lookup a = some row) (val : p.reg (.tmp 13) = word e w)
    (tag : p.reg (.tmp 14) = shadow e w) (ok : ∀ i, w = .ptr i → i ∈ support s) (f : F) :
    (Opaque.store r f).WP p (fun q =>
      Rep {s with heap := s.heap.insert a (Function.update row f w)} e q) := by
  have mem := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
  have alive := live_sub s mem
  have addr : p.reg (.val r) = .ptr (e a) := by rw [h.contents.val,ptr]; rfl
  let u := (p.put (.tmp 4) (shadow e (row f))).put (.tmp 9) (shadow e w)
  let y := edit u (e a) (.val f) (word e w)
  let z := edit y (e a) (.tag f) (shadow e w)
  have hu : Rep s e u := (h.tmp (i:=4) (by decide) _).tmp (by decide) _
  have m := hu.book.heap a alive
  have keys : y.heap.keys = u.heap.keys := edit_keys m _ _
  have my : e a ∈ y.heap.keys := keys.symm ▸ m
  have kz : z.heap.keys = u.heap.keys := (edit_keys my _ _).trans keys
  let t : Mem R F := {s with heap := s.heap.insert a (Function.update row f w)}
  have kt : t.heap.keys = s.heap.keys := by
    have eq : t.heap.keys = insert a s.heap.keys := by ext; simp [t,Finmap.mem_keys]
    rw [eq,Finset.insert_eq_of_mem mem]
  have b : Pending t (support s) (refs s) e z := by
    refine ⟨?_,hu.contents.store rd f w⟩
    rw [kt]
    apply hu.book.keep (q:=z) kz (fun _ _ => rfl)
    intros; simp [z,y]
  rw [Opaque.store,Block.WP]
  apply wp_read addr (h.book.heap a alive)
  rw [h.contents.tags a alive, show cell s a f = row f by simp [cell,rd],Block.WP,Block.WP]
  rw [show (p.put (.tmp 4) (shadow e (row f))).reg (.tmp 14) = shadow e w by simp [Mem.put,tag],
    Block.WP]
  have reg : u.reg (.val r) = .ptr (e a) := by simp [u,Mem.put,addr]
  apply wp_write reg m
  rw [show u.reg (.tmp 13) = word e w by simp [u,Mem.put,val],Block.WP]
  apply wp_write (show y.reg (.val r) = .ptr (e a) from reg) my
  rw [show y.reg (.tmp 14) = shadow e w by simp [y,u,Mem.put,tag]]
  exact (b.account (old:=row f) (by simp [z,y,u,Mem.put]) (by simp [z,y,u,Mem.put])
    ok (refs_field (s:=s) rd f w)).mono fun _ res => res.1

def clearField (r : R) (f : F) : Code R F :=
  .seq (.clear (.tmp 13)) (.seq (.clear (.tmp 14)) (store r f))

theorem Rep.clearField (h : Rep s e p) {r a row} (ptr : s.reg r = .ptr a)
    (rd : s.heap.lookup a = some row) (f : F) :
    (Opaque.clearField r f).WP p (fun q =>
      Rep {s with heap := s.heap.insert a (Function.update row f .nil)} e q) := by
  have m := (h.tmp (i:=13) (by decide) .nil).tmp (i:=14) (by decide) .nil
  exact m.store (w:=.nil) ptr rd (by simp [Mem.put,word]) (by simp [Mem.put,shadow])
    (by simp) f

end DCH.Opaque
