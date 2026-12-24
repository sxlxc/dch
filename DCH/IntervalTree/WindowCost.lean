module

public import DCH.IntervalTree.UnifiedCost
public import DCH.IntervalTree.ForcedCount
import Mathlib.Tactic

/-! Charge the complete retire or enroll phase of a real publication.
Every intermediate canonical record comes from the corresponding old
or new catalog. Thus the historical argument of every expensive
deletion is bounded by the exact fourth power, including mid-phase. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open Parametric BTree Cslib.Algorithms.Lean Set Sentinels Kinetic BucketMemory
open scoped Classical
variable {H : Type} {D : ℕ→ℕ}

def SubPublished (s : Mutable H) (A : ℕ→Set ℝ) (tag : Point→ℕ) (all : List Payload) :=
  ∀ i q,readRecord s.db.links.canonical.owner s.bounds A i=some q → mentions tag all i q

theorem sub_history {j A} (hj : 256≤j) (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ)
    (s : Mutable H) (v : Sound hp point (degree j) A s) (bounded : ∀ x ∈ s.endpoints.root.forget.keys,x ∈ Icc (-1) 1)
    (bs : Finset (Finset Point)) (part : ∀ B,Maintained.Partition B (chunkSize j)) (few : bs.card≤blockCap j)
    (ticket : ∀ p ∈ bs.biUnion id,point (tag p)=p) (pub : SubPublished s A tag (catalogs (catalogsOf bs part))) :
    ∀ u,(s.db.heaps u).epoch.history≤j^4 := by
  have row (i u) (kept : s.db.links.canonical.owner i=some u) :
      tag (point i)=i ∧ ∃ B ∈ bs,∃ c ∈ Maintained.pieces (part B).chunks, point i ∈ c.lines ∧ s.bounds i=(encode c.range.lo,encode c.range.hi) := by
    obtain ⟨r,hr,a,ha,idx,eq⟩ := pub i (s.bounds i,A i) (by simp [readRecord,kept])
    obtain ⟨B,hB,good,piece⟩ := (catalogs_spec bs part).1 r hr
    have line : a.point ∈ r.chunk.asChunk.lines := List.mem_toFinset.mpr (good.lines ▸ List.mem_map_of_mem ha)
    have vert := (Maintained.member_iff (part B) a.point).mp ⟨_,piece,line⟩
    have coord := ticket _ (Finset.mem_biUnion.mpr ⟨_,hB,upperVertices_subset _ (mem_upperChain.mp vert)⟩)
    have p : point i=a.point := idx ▸ coord
    exact ⟨(congrArg tag p).trans idx,B,hB,_,piece,p ▸ line,(congrArg Prod.fst eq).symm⟩
  have inj : s.toState.Inj point := by
    intro i k hi hk eq
    obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp hi; obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp hk
    exact (row i u hu).1.symm.trans ((congrArg tag eq).trans (row k z hz).1)
  exact fun u => secondary_history hj hp s.toState v.tree bounded v.homes point v.store inj bs few part (fun i k hk => (row i k hk).2) u (v.dense u)

theorem write_sub {g A} (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (s : Mutable H)
    (v : Sound hp point g A s) (all : List Payload) (pub : SubPublished s A tag all)
    (i : ℕ) (fresh : ∀ k,s.db.links.actual.owner k≠none → point k=point i → k=i) (d : Option Target)
    (source : ∀ t,d=some t → mentions tag all i (projection t)) :
    SubPublished (write hp point s i d).ret (Function.update A i (activityOf d)) tag all := by
  let out := (write hp point s i d).ret
  have homes := (changeLine_ok hp point s.extents s.db v.store v.distinct i fresh (d.map Target.placement) v.dense).2.2.1
  change out.db.links.canonical.owner=_ at homes
  intro k q h
  change readRecord out.db.links.canonical.owner out.bounds _ k=some q at h
  unfold readRecord at h; rw [homes] at h
  by_cases eq : k=i
  · subst k; rw [Function.update_self] at h
    cases dest : d with
    | none => simp [dest] at h
    | some t =>
      have each : projection t=q := by simpa [out,write,dest,projection] using h
      exact each ▸ source t dest
  · apply pub k q
    simpa [readRecord,out,write,eq] using h

theorem writes_work {j A} (hj : 256≤j) (mono : Monotone D) (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ)
    (s : Mutable H) (v : Sound hp point (degree j) A s) (bounded : ∀ x ∈ s.endpoints.root.forget.keys,x ∈ Icc (-1) 1)
    (bs : Finset (Finset Point)) (part : ∀ B,Maintained.Partition B (chunkSize j)) (few : bs.card≤blockCap j)
    (ticket : ∀ p ∈ bs.biUnion id,point (tag p)=p) (pub : SubPublished s A tag (catalogs (catalogsOf bs part)))
    (pool : Finset ℕ) (scope : s.Within pool) (inj : Set.InjOn point pool) (U : Finset ℕ) (labels : ∀ u ∈ s.endpoints.root.labels,u ∈ U)
    (es : List Edit) (reg : ∀ e ∈ es,e.1 ∈ pool) (good : ∀ e ∈ es,∀ t,e.2=some t → t.Good s)
    (rows : ∀ e ∈ es,∀ t,e.2=some t → mentions tag (catalogs (catalogsOf bs part)) e.1 (projection t)) :
    let z := writeAll hp point s es
    let K := rate hp (2*j^4)
    z.time+bank hp (2*j^4) U z.ret.db ≤ bank hp (2*j^4) U s.db+1+es.length*(6*K+55)+
      (failedRows hp point s es).length*(hp.factor*(D (j^4)+1)) := by
  let cap := 2*j^4
  let K := rate hp cap
  let C := hp.factor*(D (j^4)+1)
  induction es generalizing s A with
  | nil => simp [writeAll,failedRows,Nat.add_comm]
  | cons e es ih =>
    obtain ⟨i,d⟩ := e
    let dest := d.map Target.placement
    let out := (write hp point s i d).ret
    have tagOK := reg (i,d) List.mem_cons_self
    have fresh (k) (kept : s.db.links.actual.owner k≠none) (eq : point k=point i) : k=i := by
      obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp kept; exact inj (scope k u hu) tagOK eq
    have post := write_sound hp point s v i fresh d (good _ List.mem_cons_self)
    have pubs := write_sub hp point tag s v _ pub i fresh d (rows _ List.mem_cons_self)
    have pre := sub_history hj hp point tag s v bounded bs part few ticket pub
    have next := sub_history hj hp point tag out post bounded bs part few ticket pubs
    have positive : 0<j^4 := pow_pos (by omega) _
    have home (u) (held : s.db.links.actual.owner i=some u) : u ∈ U := by
      obtain ⟨z,seen,addr⟩ := v.pointers i u held
      apply labels
      cases eq : s.endpoints.root with
      | empty => rw [eq] at seen; contradiction
      | live h t =>
        rw [eq] at seen; change u ∈ Addressed.labels h t; rw [←Addressed.sites_labels,←addr]; exact List.mem_map_of_mem seen
    have step := changeLine_work hp point s.extents s.db v.store v.distinct i fresh dest U cap home
      (fun z hz => by obtain ⟨t,eq,atZ⟩ := Option.map_eq_some_iff.mp hz; rw [←atZ]; exact labels _ (Addressed.Root.owns_label ((good _ List.mem_cons_self _ eq).2.2.2)))
      (fun u _ => by have := (s.db.heaps u).epoch.subset.trans (pre u); change _≤2*j^4; omega)
      (fun k u held => labels _ (Addressed.Root.owns_label (v.homes _ _ held).2))
      (fun u _ => by
        have size := (post.store.2.1 u).2.1
        change (contents out.db u).card=(out.db.heaps u).epoch.live at size
        have bound := (out.db.heaps u).epoch.subset.trans (next u)
        change (contents out.db u).card+1≤2*j^4; omega)
    let extra := surcharge hp s.extents s.db i dest
    change (changeLine hp point s.extents s.db i dest).time+bank hp cap U out.db ≤ bank hp cap U s.db+6*K+52+extra at step
    have tail := ih out post bounded pubs (write_within hp point s v pool scope i tagOK inj d) labels
      (fun e he => reg e (List.mem_cons_of_mem _ he)) (fun e he => good e (List.mem_cons_of_mem _ he)) (fun e he => rows e (List.mem_cons_of_mem _ he))
    change (writeAll hp point out es).time+bank hp cap U (writeAll hp point out es).ret.db ≤ bank hp cap U out.db+1+es.length*(6*K+55)+(failedRows hp point out es).length*C at tail
    have price : extra ≤ if forced s.extents (s.db.links.actual.owner i) dest then C else 0 := by
      cases z : dest with
      | none => simp [extra,z,surcharge,forced]
      | some t =>
        cases k : s.db.links.actual.owner i with
        | none => simp [extra,z,k,surcharge,forced]
        | some u =>
          by_cases fit : fits (s.extents u) t.lo t.hi
          · simp [extra,z,k,surcharge,forced,fit]
          · simpa [extra,z,k,surcharge,forced,fit,C] using Nat.mul_le_mul_left hp.factor (Nat.add_le_add_right (mono (pre u)) 1)
    change (changeLine hp point s.extents s.db i dest).time+2+(writeAll hp point out es).time+1+bank hp cap U (writeAll hp point out es).ret.db ≤ bank hp cap U s.db+1+(es.length+1)*(6*K+55)+(if forced s.extents (s.db.links.actual.owner i) dest then i::failedRows hp point out es else failedRows hp point out es).length*C
    rw [Nat.add_one_mul es.length (6*K+55)]
    split_ifs at price ⊢
    all_goals try simp only [List.length_cons]
    all_goals try rw [Nat.add_one_mul (failedRows hp point out es).length C]
    all_goals dsimp only [K] at *; omega

end DCH.IntervalTree.Maintenance
