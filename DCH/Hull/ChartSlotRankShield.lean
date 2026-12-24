module

public import DCH.Hull.ChartSlotRankEmit
import Mathlib.Tactic

/-! The shape of each stored row separates stream bases, links, counted roots and queued commands from modified rank rows. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

variable {v : Tagged hs hp j} {q : Blocks.Work} {K J : Rows 9}
  {i : ℕ} {y : Fin 9 → Word} {z : Word}

def LinkWord (z : Word) := ∀x,z≠.scalar x
theorem link_null : LinkWord .nil := by intro x;simp
theorem link_ptr (i : ℕ) : LinkWord (.ptr i) := by intro x;simp
theorem link_first (f : Route h → ℕ) (xs : List (Route h)) : LinkWord (Slot.first f xs) := by
  cases xs
  · exact link_null
  · exact link_ptr _

theorem link_chain {row : Slot.Row} {r : Route h} (ok : Chain tab.addr m rs)
    (hit : r∈rs) (rd : m.lookup (tab.addr r)=some row) : LinkWord (row 0) := by
  induction rs with
  | nil => cases hit
  | cons a rs ih =>
    obtain ⟨⟨b,read_,next⟩,tail⟩ := ok
    rcases List.mem_cons.mp hit with rfl|rest
    · rw [rd] at read_;cases Option.some.inj read_
      rw [next];exact link_first _ _
    · exact ih tail rest

theorem slot_link (state : Blocks.State v db ids q m) {row : Slot.Row}
    {r : Route (epochHeight j)} (used : db.Known r) (rd : m.lookup (db.addr r)=some row) :
    LinkWord (row 0) := by
  rcases List.mem_append.mp (v.data.frame.epoch.valid.1.complete r) with active|free
  · obtain ⟨b,mem,hit⟩ := List.mem_flatten.mp active
    exact link_chain (state.ready.rank.rows b mem) hit rd
  obtain ⟨xs,eq,_,chain,_⟩ := state.ready.pool.available
  change r∈v.data.frame.epoch.head.free at free
  rw [←eq,Slot.Table.Rest] at free
  rcases List.mem_append.mp free with yes|bad
  · exact link_chain chain yes rd
  have head_ : r∈(routes _).take db.next := by
    have found := List.getElem_mem (show (routes _).idxOf r<((routes _).take db.next).length by
      rw [List.length_take,routes_len]
      exact lt_min used (serial_lt r))
    simpa using found
  have nd := routes_nd (epochHeight j)
  rw [←List.take_append_drop db.next (routes (epochHeight j))] at nd
  exact ((List.nodup_append.mp nd).2.2 _ head_ _ bad rfl).elim

def Exposed (H : Rows 9) (y : Fin 9 → Word) : Prop :=
  LinkWord (y 1) ∧
  (LinkWord (y 2) ∨
    (∃i row,y 1=.ptr i ∧ H.lookup i=some row ∧ LinkWord (row 1)) ∨
    (∃i row,y 0=.ptr i ∧ H.lookup i=some row ∧ ¬LinkWord (row 0)))

/-- A merger handle points directly at a scalar coordinate row. This
excludes every scheduler header and every issued route, live or free. -/
def Named (H : Rows 9) (y : Fin 9 → Word) : Prop :=
  ∃i row,y 0=.ptr i ∧ H.lookup i=some row ∧ ¬LinkWord (row 0)

structure Shield (H K : Rows 9) : Prop where
  base : ∀i y,H.lookup i=some y → ¬LinkWord (y 0) →
    ∃row,K.lookup i=some row ∧ row 0=y 0 ∧ row 1=y 1
  full : ∀i y,H.lookup i=some y → Exposed H y → K.lookup i=some y
  named : ∀i y,H.lookup i=some y → Named H y →
    ∃row,K.lookup i=some row ∧ row 0=y 0 ∧ row 8=y 8

theorem header_shape {addr : Route h → ℕ} {bs : Buckets (Route h)}
    (tab_ : Blocks.Table addr m ids bs) (hit : i∈ids) :
    ∃b∈bs,∃next,Blocks.HeaderAt addr m i b next := by
  induction tab_ with
  | empty => cases hit
  | cons top _ ih =>
    rcases List.mem_cons.mp hit with rfl|mem
    · exact ⟨_,List.mem_cons_self,_,top⟩
    obtain ⟨b,hb,x,ok⟩ := ih mem
    exact ⟨b,List.mem_cons_of_mem _ hb,x,ok⟩

theorem slot_shape (state : Blocks.State v db ids q m) (old : Over m H)
    {r : Route (epochHeight j)} (used : db.Known r) (rd : H.lookup (db.addr r)=some y) :
    LinkWord (y 0) ∧ ¬LinkWord (y 1) := by
  obtain ⟨row,found,num⟩ := state.ready.pool.table.read _ used
  obtain ⟨a,hit,rfl⟩ := old.lookup found
  rw [rd] at hit;cases Option.some.inj hit
  exact ⟨slot_link state used found,fun link => link _ num⟩

theorem rank_shape (state : Blocks.State v db ids q m) (old : Over m H)
    (hit : i∈ids) (rd : H.lookup i=some y) : LinkWord (y 0) ∧ ¬Exposed H y := by
  obtain ⟨b,mem,_,row,found,f,l,n,_⟩ := header_shape state.ready.rank.header hit
  obtain ⟨a,here,rfl⟩ := old.lookup found
  rw [rd] at here;cases Option.some.inj here
  change y 0=_ at f
  change y 1=_ at l
  have used (r) (hr : r∈b) := state.ready.rank.names r (List.mem_flatten.mpr ⟨b,mem,hr⟩)
  refine ⟨f.symm ▸ link_first _ _,?_⟩
  rintro ⟨_,bad|⟨j,v,ptr,look,bad⟩|⟨j,v,ptr,look,bad⟩⟩
  · exact bad _ n
  · obtain ⟨r,hr,eq⟩ := List.mem_map.mp (last_mem (l.symm.trans ptr))
    subst j;exact (slot_shape state old (used _ hr) look).2 bad
  · obtain ⟨r,hr,eq⟩ := List.mem_map.mp (first_mem (f.symm.trans ptr))
    subst j;exact bad (slot_shape state old (used _ hr) look).1

theorem shield_inside (state : Blocks.State v db ids q m) (old : Over m H) (rd : H.lookup i=some y)
    (safe : ¬LinkWord (y 0) ∨ Exposed H y) :
    i∉ids ∧ ∀u,db.Known u → i≠db.addr u := by
  constructor
  · intro hit;have h := rank_shape state old hit rd
    exact safe.elim (· h.1) h.2
  · intro u used eq;subst i
    have h := slot_shape state old used rd
    exact safe.elim (· h.1) (fun ok => h.2 ok.1)

theorem chain_unnamed {r : Route h} (old : Over m H) (chain : Chain tab.addr m rs)
    (hit : r∈rs) (rd : H.lookup (tab.addr r)=some y) : ¬Named H y := by
  induction rs with
  | nil => cases hit
  | cons a rs ih =>
    obtain ⟨⟨row,look,next_⟩,tail⟩ := chain
    rcases List.mem_cons.mp hit with rfl|mem
    · obtain ⟨z,here,rfl⟩ := old.lookup look
      rw [rd] at here;cases Option.some.inj here
      change y 0=_ at next_
      rintro ⟨b,w,ptr,at_,bad⟩
      rw [next_] at ptr
      cases rs with
      | nil => cases ptr
      | cons z zs =>
        have eq : tab.addr z=b := Word.ptr.inj ptr
        rw [←eq] at at_
        obtain ⟨second,live,link⟩ := tail.1
        obtain ⟨u,ok,rfl⟩ := old.lookup live
        rw [at_] at ok;cases Option.some.inj ok
        change w 0=_ at link
        exact bad (link.symm ▸ link_first _ _)
    · exact ih tail mem

theorem slot_unnamed (state : Blocks.State v db ids q m) (old : Over m H)
    {r : Route (epochHeight j)} (used : db.Known r) (rd : H.lookup (db.addr r)=some y) :
    ¬Named H y := by
  rcases List.mem_append.mp (v.data.frame.epoch.valid.1.complete r) with active|free
  · obtain ⟨b,mem,hit⟩ := List.mem_flatten.mp active
    exact chain_unnamed old (state.ready.rank.rows b mem) hit rd
  obtain ⟨xs,eq,_,chain,_⟩ := state.ready.pool.available
  change r∈v.data.frame.epoch.head.free at free
  rw [←eq,Slot.Table.Rest] at free
  rcases List.mem_append.mp free with yes|bad
  · exact chain_unnamed old chain yes rd
  have head_ : r∈(routes _).take db.next := by
    have found := List.getElem_mem (show (routes _).idxOf r<((routes _).take db.next).length by
      rw [List.length_take,routes_len]
      exact lt_min used (serial_lt r))
    simpa using found
  have nd := routes_nd (epochHeight j)
  rw [←List.take_append_drop db.next (routes (epochHeight j))] at nd
  exact ((List.nodup_append.mp nd).2.2 _ head_ _ bad rfl).elim

theorem named_inside (state : Blocks.State v db ids q m) (old : Over m H)
    (rd : H.lookup i=some y) (named : Named H y) :
    i∉ids ∧ ∀u,db.Known u → i≠db.addr u := by
  constructor
  · intro active
    obtain ⟨_,_,_,_,found,_,last_,_⟩ := header_shape state.ready.rank.header active
    obtain ⟨_,hit,rfl⟩ := old.lookup found
    rw [rd] at hit;cases Option.some.inj hit
    change y 1=_ at last_
    exact (rank_shape state old active rd).2 ⟨last_.symm ▸ link_first _ _,.inr (.inr named)⟩
  · intro u used eq;subst i
    exact slot_unnamed state old used rd named

theorem shield (state : Blocks.State v db ids q m) (old : Over m H)
    (eq : project H=m ∪ frame) {k : Rows 6} (dis : k.Disjoint frame) (idle : IdleRows db ids m k) :
    Shield H (RecordFields.heap (extra H) (k ∪ frame)) := by
  let K := RecordFields.heap (extra H) (k ∪ frame)
  have safe {i y} (rd : H.lookup i=some y) (hy : (¬LinkWord (y 0) ∨ Exposed H y) ∨ Named H y) :
      ∃row,K.lookup i=some row ∧ row 0=y 0 ∧ row 1=y 1 ∧ row 8=y 8 ∧ (LinkWord (y 1) → row=y) := by
    by_cases hit : i∈m
    · obtain ⟨miss,off⟩ := hy.elim (shield_inside state old rd) (named_inside state old rd)
      have origin : m.lookup i=some (low y) := by rw [←old _ hit,project_lookup,rd];rfl
      obtain ⟨row,path,x,y_,all_⟩ := idle i _ origin miss off
      have lk : K.lookup i=some (RecordFields.extend row (extra H i)) := by
        rw [show K=RecordFields.heap _ (k ∪ frame) from rfl, RecordFields.lookup,
          Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some path),path];rfl
      refine ⟨_,lk,x,y_,?_,?_⟩
      · change extra H i 2=y 8
        rw [extra,rd];rfl
      intro link
      rw [all_ link]
      have orig := congrArg (Finmap.lookup i) (recover H)
      rw [RecordFields.lookup,project_lookup,rd] at orig
      exact Option.some.inj orig
    · have in_ := Finmap.mem_of_lookup_eq_some rd
      have outside : i∉k := by
        intro yes
        have live : i∈(project H).keys := by rw [project_keys];exact in_
        rw [eq,Finmap.keys_union] at live
        exact dis _ yes ((Finset.mem_union.mp live).resolve_left hit)
      have orig := congrArg (Finmap.lookup i) (recover H)
      rw [RecordFields.lookup,eq,Finmap.lookup_union_right hit,rd] at orig
      refine ⟨y,?_,rfl,rfl,rfl,fun _ => rfl⟩
      unfold K;rw [RecordFields.lookup,Finmap.lookup_union_right outside];exact orig
  constructor
  · intro i y rd base
    obtain ⟨_,hit,x,y,_⟩ := safe rd (.inl (.inl base))
    exact ⟨_,hit,x,y⟩
  · intro i y rd ok
    obtain ⟨_,hit,_,_,_,all_⟩ := safe rd (.inl (.inr ok))
    rw [all_ ok.1] at hit;exact hit
  · intro i y rd name
    obtain ⟨_,hit,x,_,last,_⟩ := safe rd (.inr name)
    exact ⟨_,hit,x,last⟩

theorem Shield.transfer {g : Names} (hold : Shield H K) (emb : Embeds g ∅ K J)
    (closed : Closed H) (held : ∀i∈H.keys,g i=i) : Shield H J := by
  constructor
  · intro i y rd base
    obtain ⟨row,hit,x,y_⟩ := hold.base i y rd base
    have look := emb.localRow _ _ hit
    rw [held _ (Finmap.mem_of_lookup_eq_some rd)] at look
    refine ⟨_,look,?_,?_⟩
    · rw [row_apply,x,live_fixed (closed _ _ rd 0) held]
    · rw [row_apply,y_,live_fixed (closed _ _ rd 1) held]
  · intro i y rd ok
    have look := emb.localRow _ _ (hold.full i y rd ok)
    rw [held _ (Finmap.mem_of_lookup_eq_some rd)] at look
    rw [look];congr 1
    funext f;exact live_fixed (closed i y rd f) held
  · intro i y rd name
    obtain ⟨row,hit,x,last⟩ := hold.named i y rd name
    have look := emb.localRow _ _ hit
    rw [held _ (Finmap.mem_of_lookup_eq_some rd)] at look
    refine ⟨_,look,?_,?_⟩
    · rw [row_apply,x,live_fixed (closed _ _ rd 0) held]
    · rw [row_apply,last,live_fixed (closed _ _ rd 8) held]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
