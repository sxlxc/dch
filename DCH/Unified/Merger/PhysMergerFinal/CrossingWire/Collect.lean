module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Jobs

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open TieBookWrapper (Heap Row Split)
open GuardWindow.Queue GuardWindowBridge.Schedule
open scoped Classical

theorem boundJobs {x : Data} {h : Heap} {xs : List Event} {jobs : List Job} {qs rs}
    (a : Assignments x h jobs xs) (order : qs.map unpack = xs)
    (hits : List.Forall₂ Sound qs rs) : BoundJobs x h jobs (qs.zip rs) := by
  subst xs
  induction hits generalizing jobs with
  | nil => cases jobs <;> first | contradiction | trivial
  | @cons q r qs rs hit _ ih =>
    cases jobs with
    | nil => contradiction
    | cons j js =>
      obtain ⟨p,tail⟩ := a
      obtain ⟨_,result⟩ := hit
      have eq := p.pair
      simp only [contacts,unpack,result.loop,Option.map_some,Option.some.injEq,Prod.mk.injEq] at eq
      exact ⟨⟨p.box,eq.1,eq.2,p.west,p.east,p.link,p.header,p.vacant,p.alone,p.outside,p.ports⟩,
        ih tail⟩

theorem pairDividers {qs rs} (a : List.Forall₂ Sound qs rs) :
    (qs.zip rs).map Collect.sep = dividers (qs.map unpack) := by
  induction a with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) ih

/-- A symbolic divider still carries the tag that the search reads.
The first collection write changes it to the left contact pointer. -/
theorem tagged_divider_before_collect {s : WireStore} {d c q f : Heap}
    {p : Item} {ps : List Item} {x : Data} {z : Job} {zs : List Job}
    (a : Inventory s d c q (p::ps)) (jobs : ItemJobs x (p::ps) (z::zs)) :
    ¬ Hull.Boxes f (d ∪ f) (z::zs) := by
  intro boxes
  have eq : z.box = p.event.query.sep := by
    cases jobs
    rfl
  obtain ⟨w,tagged⟩ := a.divider p List.mem_cons_self
  obtain ⟨⟨row,rd,left,_⟩,_⟩ := boxes
  have rowEq := Option.some.inj ((TieBookWrapper.leftRead (f:=f) tagged).symm.trans (eq ▸ rd))
  have impossible := congrFun rowEq 0
  rw [left] at impossible
  cases impossible

theorem pending_after_collect {x : Data} {h g : Heap} {xs : List Event} {jobs : List Job} {qs rs}
    (wire : Wiring x h xs jobs) (done : Drained xs h g qs rs) :
    Pending x g jobs :=
  ((wire.matchJobs qs rs done.order done.hits).pending done (List.Subset.refl _) wire.apart).1

theorem bound_boxes {x : Data} {h g d f : Heap} {xs es : List Event} {jobs : List Job} {qs rs}
    (bound : BoundJobs x h jobs (qs.zip rs)) (done : Drained es h g qs rs)
    (same : dividers es = dividers xs)
    (dkeys : d.keys = (dividers xs).toFinset) (sep : d.Disjoint f)
    (boxes : ∀ i ∈ dividers xs, d.lookup i = g.lookup i)
    (nd : (dividers xs).Nodup) :
    Hull.Boxes f (d ∪ f) jobs := by
  have eq := (pairDividers done.hits).trans ((congrArg dividers done.order).trans same)
  have data := done.records
  suffices ∀ (zs : List Job) (ps : List Collect.Pair) (b : Heap),
      BoundJobs x h zs ps → ps ⊆ qs.zip rs → b.Disjoint f →
      b.keys = (ps.map Collect.sep).toFinset → (ps.map Collect.sep).Nodup →
      (∀ i ∈ ps.map Collect.sep, b.lookup i = g.lookup i) → Hull.Boxes f (b ∪ f) zs by
    apply this jobs (qs.zip rs) d bound (List.Subset.refl _) sep
    · rwa [eq]
    · rwa [eq]
    simpa [eq] using boxes
  intro zs ps b wire sub apart keys unique reads
  induction zs generalizing ps b with
  | nil =>
    cases ps with
    | nil =>
      have emp : b = ∅ := by
        apply Finmap.ext_lookup
        intro i
        exact Finmap.lookup_eq_none.mpr (fun m => by
          have live := Finmap.mem_keys.mpr m
          simp [keys] at live)
      simp [Hull.Boxes,emp]
    | cons => contradiction
  | cons z zs ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨a,tail⟩ := wire
      obtain ⟨r,rd,_,next⟩ := a.link
      obtain ⟨v,old,new⟩ := data p (sub List.mem_cons_self)
      rw [← a.box] at old new
      have rowEq := Option.some.inj (old.symm.trans rd)
      subst v
      have at_ : b.lookup z.box = some (Collect.saved p r) :=
        (reads _ (a.box.symm ▸ List.mem_cons_self)).trans new
      have no := (List.nodup_cons.mp unique).1
      refine ⟨⟨_,TieBookWrapper.leftRead at_,?_,?_,?_⟩,?_⟩
      · simpa +decide [Collect.saved,contact] using congrArg Word.ptr a.left
      · simpa +decide [Collect.saved,contact] using congrArg Word.ptr a.right
      · simpa +decide [Collect.saved] using next
      rw [rows_erase_union (fun hit => apart _ (Finmap.mem_of_lookup_eq_some at_) hit)]
      refine ih ps _ tail (fun _ m => sub (.tail _ m)) (rows_disjoint_erase_left apart) ?_ (List.nodup_cons.mp unique).2 ?_
      · rw [Finmap.keys_erase,keys,a.box,List.map_cons,List.toFinset_cons,Finset.erase_insert]
        simpa using no
      · intro i m
        have ne : i ≠ z.box := fun e => no (by rw [← a.box,← e]; exact m)
        exact (Finmap.lookup_erase_ne ne).trans (reads _ (.tail _ m))

theorem assignments_boxes {x : Data} {h g d f : Heap} {xs : List Event} {jobs : List Job} {qs rs}
    (a : Assignments x h jobs xs) (done : Drained xs h g qs rs)
    (dkeys : d.keys = (dividers xs).toFinset) (sep : d.Disjoint f)
    (boxes : ∀ i ∈ dividers xs, d.lookup i = g.lookup i)
    (nd : (dividers xs).Nodup) :
    Hull.Boxes f (d ∪ f) jobs :=
  bound_boxes (boundJobs a done.order done.hits) done rfl dkeys sep boxes nd

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire
