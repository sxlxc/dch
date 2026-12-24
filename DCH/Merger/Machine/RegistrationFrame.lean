module

public import DCH.Merger.Machine.PartnerCollision
import Mathlib.Tactic

/-! Footprint and ownership invariants for successive registrations.
Coordinates, caller bases, and both input successor threads are
preserved. The only previously allocated records written by a step are
the fresh input shell and any pre-existing opposite handle. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Register
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

structure Old where
  cell : Cell
  handle : ℕ
  flag : Word
deriving DecidableEq

def writes (q : Cell) (old : Option Old) := q.addr::(old.map Old.handle).toList
def reads (q : Cell) (old : Option Old) := writes q old++(old.map (fun o => o.cell.addr)).toList

structure Patch (h k : Storage) (touched : List ℕ) : Prop where
  payload : ∀ a f w, f=0 ∨ f=1 → FingerTree.Code.read h a f=some w → FingerTree.Code.read k a f=some w
  previous : ∀ a w, FingerTree.Code.read h a 8=some w → FingerTree.Code.read k a 8=some w
  outside : ∀ a f w, a∉touched → FingerTree.Code.read h a f=some w → FingerTree.Code.read k a f=some w

theorem Patch.refl (h : Storage) : Patch h h [] := ⟨fun _ _ _ _ => id,fun _ _ => id,fun _ _ _ _ => id⟩

theorem Patch.trans {h k t : Storage} {xs ys : List ℕ} (x : Patch h k xs) (y : Patch k t ys) : Patch h t (xs++ys) := by
  refine ⟨fun a f w small v => y.payload a f w small (x.payload a f w small v),fun a w v => y.previous a w (x.previous a w v),?_⟩
  intro a f w away v
  exact y.outside a f w (fun he => away (List.mem_append_right _ he)) (x.outside a f w (fun he => away (List.mem_append_left _ he)) v)

theorem Patch.base {h k : Storage} {ns : List ℕ} (keep : Patch h k ns) {q : Cell} (data : Base h q) : Base k q := by
  obtain ⟨r,lk,x,y⟩ := data
  have first := keep.payload q.base 0 (.scalar q.point.1) (.inl rfl) (by simp [FingerTree.Code.read,lk,x])
  have second := keep.payload q.base 1 (.scalar q.point.2) (.inr rfl) (by simp [FingerTree.Code.read,lk,y])
  obtain ⟨t,lt,pt⟩ := fetch first
  exact ⟨t,lt,pt,by simpa [FingerTree.Code.read,lt] using second⟩

theorem Patch.chain {h k : Storage} {ns : List ℕ} (keep : Patch h k ns) {xs : List Cell} (s : Chain h 1 xs) : Chain k 1 xs := by
  induction xs with
  | nil => trivial
  | cons q qs ih =>
    obtain ⟨r,lk,b,ne,br,tail⟩ := s
    obtain ⟨t,lt,b'⟩ := fetch (keep.payload q.addr 0 (.ptr q.base) (.inl rfl) (by simp [FingerTree.Code.read,lk,b]))
    have next := keep.payload q.addr 1 (head qs) (.inr rfl) (by simp [FingerTree.Code.read,lk,ne])
    exact ⟨t,lt,b',by simpa [FingerTree.Code.read,lt] using next,keep.base br,ih tail⟩

theorem Patch.valid {h k : Storage} {ns : List ℕ} (keep : Patch h k ns) {a p b o} (old : Valid h a p b o)
    (safe : a∉ns) : Valid k a p b o := by
  exact ⟨⟨keep.payload _ _ _ (.inl rfl) old.primary,fun d => keep.outside _ _ _ safe (old.shell d)⟩,old.owned,
    fun d q hq => ⟨(old.rows d q hq).1,keep.payload _ _ _ (.inl rfl) (old.rows d q hq).2.1,keep.base (old.rows d q hq).2.2⟩⟩

theorem fresh_fields (d : Bool) (m : Memory) (q : Cell) (dir : ℕ) :
    let t := argument d (loaded m none)
    let n := made t q.base dir (owners d q none)
    ∀ a f w, a≠q.addr ∨ f≠2 → FingerTree.Code.read m.heap a f=some w → FingerTree.Code.read n.heap a f=some w := by
  let t := argument d (loaded m none)
  let o := owners d q none
  let h := t.heap.insert t.fresh (handleRow q.base dir o)
  have heap : t.heap=m.heap := by cases d <;> rfl
  have ex : Extends m.heap h := by rw [←heap];exact Extends.insert _ _ _ t.fresh_absent
  dsimp only
  intro a f w safe rd
  change FingerTree.Code.read (backlink (backlink h t.fresh o.left) t.fresh o.right) a f=some w
  cases d <;> simpa [o,owners,backlink,read_set_other _ _ _ _ _ _ safe] using (Extends.read ex rd)

theorem fresh_patch (d : Bool) (m : Memory) (q : Cell) (dir : ℕ) :
    let t := argument d (loaded m none)
    let n := made t q.base dir (owners d q none)
    Patch m.heap n.heap (writes q none) := by
  have kept := fresh_fields d m q dir
  exact ⟨fun a f w small => kept a f w (.inr (by rcases small with rfl|rfl <;> decide)),
    fun a w => kept a 8 w (.inr (by decide)),fun a f w sep => kept a f w (.inl (by simpa [writes] using sep))⟩

theorem collision_patch (d : Bool) (m : Memory) (q : Cell) (o : Old) :
    Patch m.heap (joined d m q o.cell o.handle).heap (writes q (some o)) := by
  constructor
  · intro a f w small rd
    exact (changed_read m.heap _ _ _ _ f (.inr (by rcases small with rfl|rfl <;> cases d <;> decide))
      (.inr (by rcases small with rfl|rfl <;> decide))).trans rd
  · intro a w rd
    exact (changed_read m.heap _ _ _ _ 8 (.inr (by cases d <;> decide)) (.inr (by decide))).trans rd
  · intro a f w sep rd
    obtain ⟨x,y⟩ : a≠q.addr ∧ a≠o.handle := by simpa [writes] using sep
    exact (changed_read _ _ _ _ _ _ (.inl y) (.inl x)).trans rd

def Prepared (h : Storage) (d : Bool) (dir : ℕ) (q : Cell) (o : Option Old) :=
  FingerTree.Code.read h q.addr 5=some (ptr (o.map (fun z => z.cell.addr))) ∧
  ∀ z, o=some z → Entry h d dir q.point z.cell z.handle z.flag ∧ z.handle≠q.addr

theorem Prepared.copy {h k : Storage} {d dir q o ns} (x : Prepared h d dir q o) (keep : Patch h k ns)
    (away : (reads q o).Disjoint ns) : Prepared k d dir q o := by
  have qs : q.addr∉ns := away (by simp [reads,writes])
  refine ⟨keep.outside _ _ _ qs x.1,?_⟩
  intro z hz
  subst o
  have ha : z.handle∉ns := away (by simp [reads,writes])
  have sh : z.cell.addr∉ns := away (by simp [reads])
  obtain ⟨e,sep⟩ := x.2 z rfl
  exact ⟨⟨keep.valid e.valid ha,keep.outside _ _ _ sh e.backlink,keep.outside _ _ _ ha e.parent,
    keep.outside _ _ _ ha e.marked⟩,sep⟩

theorem Installed.copy {h k : Storage} {d dir q other a base flag ns} (x : Installed h d dir q other a base flag)
    (keep : Patch h k ns) (ha : a∉ns) (sh : ∀ b y, (owners d q other).atSide b=some y → y.addr∉ns) :
    Installed k d dir q other a base flag :=
  ⟨keep.valid x.valid ha,fun b v cur => keep.outside _ _ _ (sh b v cur) (x.back b v cur),
    keep.outside _ _ _ ha x.parent,keep.outside _ _ _ ha x.marked,fun n f hf => keep.outside _ _ _ ha (x.freshFields n f hf)⟩

end DCH.Merger.Physical.SharedHandle.Register
