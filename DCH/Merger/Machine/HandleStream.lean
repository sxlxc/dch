module

public import DCH.Merger.Machine.HandleEmit
import Mathlib.Tactic

/-! The storage invariant of a two-way handle-creation stream. Each
input shell gets one backlink. All older handles, coordinates, and
fields outside the consumed backlinks survive. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Alignment
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open scoped Classical

abbrev addresses (xs ys : List Cell) := (xs++ys).map Cell.addr

structure Effect (h k : Storage) (touched : List ℕ) : Prop where
  keys : h.keys ⊆ k.keys
  read : ∀ a f w, FingerTree.Code.read h a f=some w → (a∉touched ∨ f≠2) → FingerTree.Code.read k a f=some w

theorem Effect.identity (h : Storage) : Effect h h [] := ⟨fun _ => id,fun _ _ _ ok _ => ok⟩

structure Item where
  group : Group
  addr : ℕ

def Item.Ok (e : Item) (h : Storage) (dir : ℕ) :=
  Valid h e.addr e.group.primary.point e.group.primary.base e.group.owners ∧ Backlinks h e.addr e.group.owners ∧
    FingerTree.Code.read h e.addr 8=some (.ptr dir) ∧ FingerTree.Code.read h e.addr 2=some .nil

theorem Item.copy {e : Item} {h k : Storage} {dir ns} (ok : e.Ok h dir) (eff : Effect h k ns)
    (untouched : e.addr∉ns) (shells : ∀ d q, e.group.owners.atSide d=some q → q.addr∉ns) : e.Ok k dir := by
  obtain ⟨⟨fields,owner_,rows⟩,back,parent,mark⟩ := ok
  have coords (d : Bool) (q : Cell) (cur : e.group.owners.atSide d=some q) : HasPayload k q := by
    obtain ⟨_,sh,br,lk,x,y⟩ := rows _ _ cur
    have x' := eff.read q.base 0 (.scalar q.point.1) (by simp [FingerTree.Code.read,lk,x]) (.inr (by decide))
    have y' := eff.read q.base 1 (.scalar q.point.2) (by simp [FingerTree.Code.read,lk,y]) (.inr (by decide))
    obtain ⟨r,lk',px⟩ := fetch x'
    exact ⟨eff.read _ _ _ sh (.inr (by decide)),r,lk',px,by simpa [FingerTree.Code.read,lk'] using y'⟩
  exact ⟨⟨⟨eff.read _ _ _ fields.primary (.inl untouched),fun d => eff.read _ _ _ (fields.shell d) (.inl untouched)⟩,
    owner_,fun d q c => ⟨(rows d q c).1,coords d q c⟩⟩,
    fun d q c => eff.read _ _ _ (back d q c) (.inl (shells d q c)),eff.read _ _ _ parent (.inl untouched),eff.read _ _ _ mark (.inl untouched)⟩

theorem Effect.chain {h k : Storage} {ns : List ℕ} (eff : Effect h k ns) {xs : List Cell}
    (chain : Chain h 1 xs) : Chain k 1 xs := by
  induction xs with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨r,lk,base,next,⟨br,bl,x,y⟩,rest⟩ := chain
    have old (f : Fin 9) (nf : f≠2) : FingerTree.Code.read k p.addr f=some (r f) :=
      eff.read _ _ _ (by simp [FingerTree.Code.read,lk]) (.inr nf)
    have oldB (f : Fin 9) (nf : f≠2) : FingerTree.Code.read k p.base f=some (br f) :=
      eff.read _ _ _ (by simp [FingerTree.Code.read,bl]) (.inr nf)
    obtain ⟨v,lv,b⟩ := fetch (old 0 (by decide))
    obtain ⟨u,lu,xx⟩ := fetch (oldB 0 (by decide))
    exact ⟨v,lv,b.trans base,by simpa [FingerTree.Code.read,lv,next] using old 1 (by decide),
      ⟨u,lu,xx.trans x,by simpa [FingerTree.Code.read,lu,y] using oldB 1 (by decide)⟩,ih rest⟩

def Group.shells (g : Group) := addresses (g.before false []) (g.before true [])

theorem Group.in_shells (g : Group) (d : Bool) (q : Cell) (cur : g.owners.atSide d=some q) : q.addr∈g.shells := by
  apply List.mem_map_of_mem
  cases d
  · exact List.mem_append_left _ (g.before_mem false [] q cur)
  · exact List.mem_append_right _ (g.before_mem true [] q cur)

theorem Group.effects (g : Group) (m : Memory) (dir : ℕ) (xs ys : List Cell) : Effect m.heap (moved g m dir xs ys).heap g.shells := by
  have eq : (moved g m dir xs ys).heap.keys=insert m.fresh m.heap.keys := by
    simp [moved,created,made,prepared,Memory.fresh,Memory.set,backlink_keys,insertKeys]
  refine ⟨eq ▸ Finset.subset_insert ..,?_⟩
  intro a f w rd safe
  exact created_field g m dir rd (safe.imp_left (fun h d c hc e => h (e ▸ g.in_shells d c hc)))

theorem Group.split_shells (g : Group) (xs ys : List Cell) :
    (addresses (g.before false xs) (g.before true ys)).Perm (g.shells++addresses xs ys) := by
  cases g <;> simp [addresses,shells,before,owners,Owners.atSide]

theorem Group.drop_chain (g : Group) {h : Storage} (d : Bool) (xs : List Cell) (ok : Chain h 1 (g.before d xs)) :
    Chain h 1 xs := by cases eq : g.owners.atSide d <;> simp [before,eq] at ok <;> first | exact ok | exact ok.tail

def Increasing (xs : List Cell) := xs.Pairwise (fun p q => p.point.1<q.point.1)

theorem Group.drop_order (g : Group) (d : Bool) (xs : List Cell) (ok : Increasing (g.before d xs)) :
    Increasing xs := by cases eq : g.owners.atSide d <;> simp [Increasing,before,eq] at ok <;> first | exact ok | exact ok.2

structure Outcome (m n : Memory) (xs ys : List Cell) (dir : ℕ) (entries : List Item) : Prop where
  effect : Effect m.heap n.heap (addresses xs ys)
  left : entries.filterMap (fun e => e.group.owners.left)=xs
  right : entries.filterMap (fun e => e.group.owners.right)=ys
  points : (entries.map (fun e => e.group.primary.point)).Nodup
  handles : (entries.map Item.addr).Nodup
  fresh : ∀ e ∈ entries, e.addr∉m.heap.keys
  ok : ∀ e ∈ entries, e.Ok n.heap dir
  size : n.heap.keys.card=m.heap.keys.card+entries.length
  ready : Input n [] [] dir
  clearIncoming : ∀ e∈entries,FingerTree.Code.read n.heap e.addr 5=some .nil

theorem Outcome.primary_mem {m n xs ys dir entries} (o : Outcome m n xs ys dir entries) {e : Item} (he : e∈entries) :
    e.group.primary ∈ xs++ys := by
  rw [←o.left,←o.right]
  have eq := e.group.select
  cases l : e.group.owners.left with
  | none => exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨e,he,by simpa [l] using eq⟩)
  | some p => exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨e,he,by simpa [l] using eq⟩)

end DCH.Merger.Physical.SharedHandle.Alignment
