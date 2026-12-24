module

public import DCH.IntervalTree.WindowCost
import Mathlib.Tactic

/-! One measured publication, including both write phases and every
chunk search. A full catalog bounds historical size throughout either
phase. The number of forced removals is measured on the same physical
run used by the deletion and promotion theorems. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open Parametric Cslib.Algorithms.Lean Set Sentinels Kinetic BTree BucketMemory
open scoped Classical
variable {H : Type} {D : ℕ→ℕ}

theorem writeAll_join_time (hp : VerticalHeap H D) (point : ℕ→Point) (s : Mutable H) (a b : List Edit) :
    (writeAll hp point s a).time+(writeAll hp point (writeAll hp point s a).ret b).time=
      (writeAll hp point s (a++b)).time+1 := by
  induction a generalizing s with
  | nil => simp [writeAll,Nat.add_comm]
  | cons e es ih =>
    have eq := ih (write hp point s e.1 e.2).ret
    simp only [List.cons_append,writeAll]; omega

theorem report_overhead (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (s : Mutable H) (rs : List Payload) :
    (writeReports hp point tag s rs).time≤(writeAll hp point s (rs.flatMap (resolve s tag))).time+
      (rs.map (fun r => (location s (encode r.range.lo) (encode r.range.hi)).time+3*r.arcs.length+4)).sum := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    let first := writeChunk hp point tag s r.range r.arcs
    have tree := (report_fields hp point tag s r).1
    change first.ret.endpoints=s.endpoints at tree
    have loc : location first.ret=location s := by funext a b; simp [location,tree]
    have es : resolve first.ret tag=resolve s tag := by funext p; simp [resolve,loc]
    let one := writeAll hp point s (resolve s tag r)
    have time : first.ret=one.ret ∧ first.time≤one.time+(location s (encode r.range.lo) (encode r.range.hi)).time+3*r.arcs.length+1 := by
      cases atU : (location s (encode r.range.lo) (encode r.range.hi)).ret <;> simp [first,one,writeChunk,resolve,atU,writeAll] <;> omega
    have tail := ih first.ret
    rw [es,loc] at tail
    have join := writeAll_join_time hp point s (resolve s tag r) (rs.flatMap (resolve s tag))
    rw [show (writeAll hp point s (resolve s tag r)).ret=first.ret from time.1.symm] at join
    change one.time+_= _ at join
    change first.time+(writeReports hp point tag first.ret rs).time+1≤_
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons]
    omega

theorem cleared {g A} (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ)
    (s : Mutable H) (v : Sound hp point g A s) (pool : Finset ℕ) (scope : s.Within pool) (inj : Set.InjOn point pool)
    (frame old : List Payload) (pub : Published s A tag (frame++old)) (off : ∀ i ∈ reportHandles tag frame,i ∉ reportHandles tag old)
    (reg : ∀ i ∈ reportHandles tag old,i ∈ pool) :
    let es := retiredRows (reportHandles tag old)
    let out := (writeAll hp point s es).ret
    Published out (afterActivity A es) tag frame := by
  let es := retiredRows (reportHandles tag old)
  let out := (writeAll hp point s es).ret
  have geo (e : Edit) (mem : e ∈ es) (t : Target) (eq : e.2=some t) : t.Good s := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem; contradiction
  have homes := (writeAll_sound hp point s v pool scope inj es (fun e he => by obtain ⟨i,m,rfl⟩ := List.mem_map.mp he; exact reg i m) geo).2.2.2.2
  have fields := (writes_fields hp point s es).2
  dsimp only
  intro i q
  change readRecord out.db.links.canonical.owner out.bounds _ i=some q ↔ _
  rw [show out.db.links.canonical.owner=_ from homes,show out.bounds=_ from fields]
  rcases projected (c:=s.db.links.canonical.owner) (b:=s.bounds) (A:=A) es i with ⟨miss,ret⟩|⟨d,found,ret⟩
  · have absent : i ∉ reportHandles tag old := by simpa [es,retiredRows,Function.comp_def] using miss
    rw [ret,pub,mentions_append]; exact or_iff_left (fun h => absent (mem_reportHandles.mpr ⟨_,h⟩))
  · obtain ⟨k,mem,eq⟩ := List.mem_map.mp found
    have emptyD : d=none := (Prod.mk.inj eq).2.symm
    rw [ret,emptyD]; simp only [Option.map_none,reduceCtorEq,false_iff]
    intro h; exact off i (mem_reportHandles.mpr ⟨_,h⟩) ((Prod.mk.inj eq).1 ▸ mem)

theorem keys_published {g A} (hg : 2≤g) (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ)
    (s : Mutable H) (v : Sound hp point g A s) (pool : Finset ℕ) (scope : s.Within pool) (rs : List Payload)
    (pub : Published s A tag rs) (xs : List ℝ) : Published (keys hp g point s xs).ret A tag rs := by
  have ⟨_,_,_,canon,bounds⟩ := keys_sound hg hp point s v pool scope xs
  intro i q; rw [←pub]
  unfold readRecord; rw [bounds]
  cases old : s.db.links.canonical.owner i with
  | none => simp [(canon i).mpr old]
  | some u =>
    obtain ⟨k,hk⟩ := Option.ne_none_iff_exists'.mp (show (keys hp g point s xs).ret.db.links.canonical.owner i≠none by intro h; have := (canon i).mp h; rw [old] at this; contradiction)
    simp [hk]

theorem retired_failures (hp : VerticalHeap H D) (point : ℕ→Point) (s : Mutable H) (gone : List ℕ) :
    failedRows hp point s (retiredRows gone)=[] := by
  induction gone generalizing s with
  | nil => rfl
  | cons k ks ih => simpa [retiredRows,failedRows,forced] using ih (write hp point s k none).ret

theorem installation_work {j A} (hj : 256≤j) (mono : Monotone D) (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ)
    (s : Mutable H) (v : Sound hp point (degree j) A s) (bounded : ∀ x ∈ s.endpoints.root.forget.keys,x ∈ Icc (-1) 1)
    (bs cs : Finset (Finset Point)) (oldPart newPart : ∀ B,Maintained.Partition B (chunkSize j))
    (few : bs.card≤blockCap j ∧ cs.card≤blockCap j) (ticket : ∀ p ∈ bs.biUnion id,point (tag p)=p)
    (ticket' : ∀ p ∈ cs.biUnion id,point (tag p)=p) (pool : Finset ℕ) (scope : s.Within pool) (inj : Set.InjOn point pool)
    (frame old born : List Payload) (pub : Published s A tag (frame++old))
    (prior : ∀ r ∈ frame++old,r ∈ catalogs (catalogsOf bs oldPart))
    (now : ∀ r ∈ frame++born,r ∈ catalogs (catalogsOf cs newPart))
    (off : ∀ i ∈ reportHandles tag frame,i ∉ reportHandles tag old) (gone : ∀ i ∈ reportHandles tag old,i ∈ pool)
    (allowed : ∀ r ∈ born,∀ a ∈ r.arcs,tag a.point ∈ pool) (U : Finset ℕ) :
    let ids := reportHandles tag old
    let k := keys hp (degree j) point s (endpointStream born)
    let z := transact hp point tag (degree j) s ids born
    let overhead := (born.map (fun r => (location k.ret (encode r.range.lo) (encode r.range.hi)).time+3*r.arcs.length+4)).sum
    let cap := 2*j^4
    let fees := 6*rate hp cap+55
    (∀ u ∈ k.ret.endpoints.root.labels,u ∈ U) →
      z.time+bank hp cap U z.ret.db ≤ k.time+bank hp cap U k.ret.db+overhead+4*born.length+ids.length+5+
        (ids.length+(reportHandles tag born).length)*fees+
        (tested hp point tag (degree j) s ids born).length*(hp.factor*(D (j^4)+1)) := by
  let g := degree j
  let ids := reportHandles tag old
  let k := keys hp g point s (endpointStream born)
  let drop := retiredRows ids
  let cut := writeAll hp point k.ret drop
  let es := born.flatMap (resolve k.ret tag)
  let put := writeAll hp point cut.ret es
  let cap := 2*j^4
  let fee := 6*rate hp cap+55
  dsimp only
  intro labels
  have hg := (epoch_parameters hj).1
  obtain ⟨ready,scope',ks,_,_⟩ := keys_sound hg hp point s v pool scope (endpointStream born)
  have inRange (x) (hx : x ∈ k.ret.endpoints.root.forget.keys) : x ∈ Icc (-1) 1 := by
    rcases (ks x).mp hx with emitted|before
    · obtain ⟨r,_,m⟩ := List.mem_flatMap.mp emitted
      rcases List.mem_cons.mp m with rfl|only
      · exact encode_bounded _
      · obtain rfl := List.mem_singleton.mp only; exact encode_bounded _
    · exact bounded x before
  have oldPub := keys_published hg hp point tag s v pool scope (frame++old) pub (endpointStream born)
  have sub {w : Mutable H} {P tag A all} (p : Published w A tag P) (incl : ∀ r ∈ P,r ∈ all) : SubPublished w A tag all := by
    intro i row read; obtain ⟨r,hr,a,ha,idx,geo⟩ := (p i row).mp read; exact ⟨r,incl _ hr,a,ha,idx,geo⟩
  have geo (r) (hr : r ∈ born) := (catalogs_spec cs newPart).1 r (now r (List.mem_append_right _ hr))
  have data := resolved_valid hg hp point tag s v pool scope ids born gone allowed (fun r hr => by obtain ⟨B,_,v,_⟩ := geo r hr; exact ⟨B,v⟩)
  have regD e (he : e ∈ drop) := data.1 e (List.mem_append_left _ he)
  have goodD e (he : e ∈ drop) := data.2.1 e (List.mem_append_left _ he)
  have cutWork := writes_work hj mono hp point tag k.ret ready inRange bs oldPart few.1 ticket (sub oldPub prior)
    pool scope' inj U labels drop regD goodD (fun e he _ ht => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp he; contradiction)
  have emptyHits := retired_failures hp point k.ret ids
  have post := writeAll_sound hp point k.ret ready pool scope' inj drop regD goodD
  have tree : cut.ret.endpoints=k.ret.endpoints := post.2.2.1
  have locations : location cut.ret=location k.ret := by funext a b; simp [location,tree]
  have resolved : resolve cut.ret tag=resolve k.ret tag := by funext r; simp [resolve,locations]
  have clear := cleared hp point tag k.ret ready pool scope' inj frame old oldPub off gone
  have present (r) (hr : r ∈ born) := And.intro ((ks _).mpr (.inl (List.mem_flatMap.mpr ⟨r,hr,List.mem_cons_self⟩))) ((ks _).mpr (.inl (List.mem_flatMap.mpr ⟨r,hr,List.mem_cons_of_mem _ List.mem_cons_self⟩)))
  have records := edit_lookup k.ret ready.tree ready.fields tag born present
  have input (e : Edit) (he : e ∈ es) (t : Target) (ht : e.2=some t) : mentions tag (catalogs (catalogsOf cs newPart)) e.1 (projection t) := by
    obtain ⟨x,eq,r,h,a,m,idEq,fields⟩ := records.1 e.1 e.2 he
    obtain rfl := Option.some.inj (eq.symm.trans ht)
    exact ⟨r,now r (List.mem_append_right _ h),a,m,idEq,fields⟩
  have putWork := writes_work hj mono hp point tag cut.ret post.1 (fun x hx => inRange x (tree ▸ hx)) cs newPart few.2 ticket'
    (sub clear (fun r hr => now r (List.mem_append_left _ hr))) pool post.2.1 inj U (fun u hu => labels u (tree ▸ hu)) es
    (fun e he => data.1 e (List.mem_append_right _ he)) (fun e he t ht => by
      have spec := data.2.1 e (List.mem_append_right _ he) t ht; simpa [Target.Good,tree] using spec) input
  have extra := report_overhead hp point tag cut.ret born
  rw [resolved,locations] at extra
  have eq := reports_run hp point tag cut.ret born; rw [resolved] at eq
  have len : es.length=(reportHandles tag born).length := by simpa only [List.length_map] using congrArg List.length (resolve_keys k.ret ready.tree ready.fields tag born present)
  change cut.time+bank hp cap U cut.ret.db≤bank hp cap U k.ret.db+1+drop.length*fee+(failedRows hp point k.ret drop).length*_ at cutWork
  rw [show failedRows hp point k.ret drop=[] from emptyHits,show drop.length=ids.length from List.length_map _] at cutWork
  change put.time+bank hp cap U put.ret.db≤bank hp cap U cut.ret.db+1+es.length*fee+(tested hp point tag g s ids born).length*_ at putWork
  rw [len] at putWork
  change (writeReports hp point tag cut.ret born).time≤put.time+_ at extra
  change 4*born.length+ids.length+k.time+cut.time+(writeReports hp point tag cut.ret born).time+3+bank hp cap U (writeReports hp point tag cut.ret born).ret.db≤k.time+bank hp cap U k.ret.db+_+4*born.length+ids.length+5+(ids.length+(reportHandles tag born).length)*fee+_
  rw [show (writeReports hp point tag cut.ret born).ret=put.ret from eq,Nat.add_mul]
  simp only [List.length_nil,Nat.zero_mul,Nat.add_zero] at cutWork
  dsimp only [k,g,ids] at *
  omega

end DCH.IntervalTree.Maintenance
