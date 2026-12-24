module

public import DCH.IntervalTree.ChunkWrite
import Mathlib.Tactic

/-! Install or retire a stream of line records, and retain the certified
address/bookkeeping invariants during the partial update. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open BTree Parametric Cslib.Algorithms.Lean Set Sentinels
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

def Mutable.Within (s : Mutable H) (pool : Finset ℕ) := ∀ i u, s.db.links.actual.owner i=some u → i ∈ pool

theorem write_within {g activity} (hp : VerticalHeap H D) (point : ℕ → Point) (s : Mutable H)
    (v : Sound hp point g activity s) (pool : Finset ℕ) (inside : s.Within pool)
    (i : ℕ) (inPool : i ∈ pool) (unique : Set.InjOn point pool) (dest : Option Target) :
    (write hp point s i dest).ret.Within pool := by
  have fresh (j) (kept : s.db.links.actual.owner j≠none) (eq : point j=point i) : j=i := by
    obtain ⟨u,atU⟩ := Option.ne_none_iff_exists'.mp kept; exact unique (inside j u atU) inPool eq
  let d := dest.map Target.placement
  obtain ⟨_,_,_,_,rule⟩ := BucketMemory.changeLine_ok hp point s.extents s.db v.store v.distinct i fresh d v.dense
  obtain ⟨_,_,_,mid⟩ := BucketMemory.revise_ok hp point s.extents s.db v.store v.distinct i fresh d
  intro j u occ
  by_cases hit : j=i
  · exact hit ▸ inPool
  · cases was : s.db.links.actual.owner j with
    | none =>
      have gone := (congrFun mid j).trans ((Function.update_of_ne hit ..).trans was)
      rw [show (write hp point s i dest).ret.db.links.actual.owner j=_ from rule j] at occ
      simp [gone] at occ
    | some k => exact inside j k was

abbrev Edit := ℕ × Option Target

def writeAll (hp : VerticalHeap H D) (point : ℕ → Point) (s : Mutable H) : List Edit → TimeM ℕ (Mutable H)
  | [] => ⟨s,1⟩
  | (i,d)::xs =>
    let first := write hp point s i d
    let rest := writeAll hp point first.ret xs
    ⟨rest.ret,first.time+rest.time+1⟩

def afterActivity (a : ℕ → Set ℝ) : List Edit → ℕ → Set ℝ
  | [] => a
  | (i,d)::xs => afterActivity (Function.update a i (activityOf d)) xs

def afterHomes (c : ℕ → Option ℕ) : List Edit → ℕ → Option ℕ
  | [] => c
  | (i,d)::xs => afterHomes (Function.update c i (d.map fun z => z.placement.node)) xs

theorem writeAll_sound {g activity} (hp : VerticalHeap H D) (point : ℕ → Point) (s : Mutable H)
    (v : Sound hp point g activity s) (pool : Finset ℕ) (inside : s.Within pool) (unique : Set.InjOn point pool)
    (edits : List Edit) (handles : ∀ e ∈ edits, e.1 ∈ pool)
    (good : ∀ e ∈ edits, ∀ t, e.2=some t → t.Good s) :
    let out := (writeAll hp point s edits).ret
    Sound hp point g (afterActivity activity edits) out ∧ out.Within pool ∧
      out.endpoints=s.endpoints ∧ out.extents=s.extents ∧
      out.db.links.canonical.owner=afterHomes s.db.links.canonical.owner edits := by
  induction edits generalizing activity s with
  | nil => exact ⟨v,inside,rfl,rfl,rfl⟩
  | cons e xs ih =>
    rcases e with ⟨i,d⟩
    have present := handles _ List.mem_cons_self
    have fresh (j) (kept : s.db.links.actual.owner j≠none) (eq : point j=point i) : j=i := by
      obtain ⟨u,atU⟩ := Option.ne_none_iff_exists'.mp kept; exact unique (inside j u atU) present eq
    let mid := (write hp point s i d).ret
    have ok : Sound hp point g (Function.update activity i (activityOf d)) mid :=
      write_sound hp point s v i fresh d (good _ List.mem_cons_self)
    have ⟨last,allowed,endpt,fields,home⟩ := ih mid ok (write_within hp point s v pool inside i present unique d)
      (fun e he => handles e (List.mem_cons_of_mem _ he)) (fun e he t ht => good e (List.mem_cons_of_mem _ he) t ht)
    have one := (BucketMemory.changeLine_ok hp point s.extents s.db v.store v.distinct i fresh (d.map Target.placement) v.dense).2.2.1
    refine ⟨last,allowed,endpt,fields,?_⟩
    change _ = afterHomes _ xs
    rw [show (writeAll hp point s ((i,d)::xs)).ret.db.links.canonical.owner = _ from home,show mid.db.links.canonical.owner=_ from one]
    cases d <;> rfl

def blockEdits (getId : Point → ℕ) (I : Range) (u : ℕ) (arcs : List Arc) : List Edit :=
  arcs.map (fun a => (getId a.point,some ⟨(encode I.lo,encode I.hi),⟨u,a.lo,a.hi⟩⟩))

def writeChunk (hp : VerticalHeap H D) (point : ℕ → Point) (getId : Point → ℕ) (s : Mutable H)
    (I : Range) (arcs : List Arc) : TimeM ℕ (Mutable H) :=
  let home := location s (encode I.lo) (encode I.hi)
  match home.ret with
  | none => ⟨s,home.time+1⟩
  | some u =>
    let work := writeAll hp point s (blockEdits getId I u arcs)
    ⟨work.ret,home.time+3*arcs.length+work.time+1⟩

theorem writeChunk_sound {g activity} (hp : VerticalHeap H D) (point : ℕ → Point) (getId : Point → ℕ) (s : Mutable H)
    (v : Sound hp point g activity s) (pool : Finset ℕ) (inside : s.Within pool) (unique : Set.InjOn point pool)
    (I : Range) (arcs : List Arc) (member : ∀ a ∈ arcs, getId a.point ∈ pool)
    (fits : ∀ a ∈ arcs, I.lo≤a.lo ∧ a.lo≤a.hi ∧ a.hi≤I.hi)
    (left : encode I.lo ∈ s.endpoints.root.forget.keys) (right : encode I.hi ∈ s.endpoints.root.forget.keys) :
    ∃ u, (location s (encode I.lo) (encode I.hi)).ret=some u ∧
      let out := (writeChunk hp point getId s I arcs).ret
      let edits := blockEdits getId I u arcs
      Sound hp point g (afterActivity activity edits) out ∧ out.Within pool ∧
      out.endpoints=s.endpoints ∧ out.extents=s.extents ∧ out.db.links.canonical.owner=afterHomes s.db.links.canonical.owner edits := by
  obtain ⟨u,where_,owner,_,_⟩ := location_ok s v.tree v.fields _ _ (strict.monotone I.sorted) left right
  refine ⟨u,where_,?_⟩
  simp only [writeChunk,where_]
  apply writeAll_sound hp point s v pool inside unique
  · intro e he; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he; exact member a ha
  · intro e he z eq; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    obtain rfl := Option.some.inj eq
    have p := fits a ha; exact ⟨strict.monotone p.1,strict.monotone p.2.1,strict.monotone p.2.2,owner⟩

end DCH.IntervalTree.Maintenance
