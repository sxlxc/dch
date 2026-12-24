module

public import DCH.IntervalTree.EndpointClock
import Mathlib.Tactic

/-! Full cost of a mutable publication against the epoch's two
telescoping accounts. The right-hand side is linear in chunk count
times the search bound, line count times the secondary insertion
bound, and the physically observed failed span tests times D(j^4). -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open Parametric Cslib.Algorithms.Lean Set Sentinels Kinetic BTree BucketMemory
open scoped Classical
variable {H : Type} {D : ℕ→ℕ}

theorem search_overhead {j} (hj : 256≤j) (s : Mutable H) (valid : s.endpoints.Valid (degree j)) (fields : s.Valid)
    (bound : s.endpoints.root.forget.keys.length≤2^(j+6)) (tag : Point→ℕ) (rs : List Payload)
    (seen : ∀ r ∈ rs, encode r.range.lo ∈ s.endpoints.root.forget.keys ∧ encode r.range.hi ∈ s.endpoints.root.forget.keys) :
    (rs.map (fun r => (location s (encode r.range.lo) (encode r.range.hi)).time+3*r.arcs.length+4)).sum≤
      rs.length*(20*j+5)+3*(reportHandles tag rs).length := by
  have hg := (epoch_parameters hj).1
  let n := s.endpoints.root.forget.keys.length
  let L := degreeLog j
  have ⟨five,clog,depth,_⟩ := epoch_logs hj bound
  have b := (Cached.Root.bounds hg s.endpoints.root.forget valid.1).1
  change s.endpoints.root.forget.height≤Nat.log (degree j) n+1 at b
  have coeff : 2*Nat.clog 2 (2*degree j)+2 ≤ 3*L := by rw [clog]; change 5≤L at five; omega
  have part := Nat.mul_le_mul (show s.endpoints.root.forget.height+1≤Nat.log (degree j) n+2 by omega) coeff
  have p : (s.endpoints.root.forget.height+1)*(2*Nat.clog 2 (2*degree j)+2) ≤ 20*j := by
    change (Nat.log (degree j) n+2)*L≤4*j at depth; nlinarith
  induction rs with
  | nil => simp [reportHandles]
  | cons r rs ih =>
    have bill := (location_ok s valid fields _ _ (strict.monotone r.range.sorted) (seen r List.mem_cons_self).1 (seen r List.mem_cons_self).2)
    obtain ⟨_,_,_,_,cost⟩ := bill
    have tail := ih (fun r hr => seen r (List.mem_cons_of_mem _ hr))
    change _≤(rs.length+1)*(20*j+5)+3*((r.arcs.map (tag ∘ Arc.point))++reportHandles tag rs).length
    simp only [List.map_cons,List.sum_cons,List.length_append,List.length_map]
    rw [Nat.add_one_mul rs.length _,Nat.mul_add 3 r.arcs.length (reportHandles tag rs).length]; omega

theorem transaction_budget {j A} (hj : 256≤j) (mono : Monotone D) (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ)
    (s : Mutable H) (v : Sound hp point (degree j) A s) (bs cs : Finset (Finset Point))
    (part nextPart : ∀ B,Maintained.Partition B (chunkSize j)) (few : bs.card≤blockCap j ∧ cs.card≤blockCap j)
    (repr : Rep j hp point bs A s.toState) (apart : (↑bs : Set (Finset Point)).Pairwise Disjoint) (separate : PairSeparated (↑(bs.biUnion id) : Set Point))
    (ticket : ∀ p ∈ bs.biUnion id,point (tag p)=p) (ticket' : ∀ p ∈ cs.biUnion id,point (tag p)=p)
    (pool : Finset ℕ) (scope : s.Within pool) (inj : Set.InjOn point pool) (frame old born : List Payload)
    (pub : Published s A tag (frame++old)) (prior : ∀ r ∈ frame++old,r ∈ catalogs (catalogsOf bs part))
    (now : ∀ r ∈ frame++born,r ∈ catalogs (catalogsOf cs nextPart))
    (off : ∀ i ∈ reportHandles tag frame,i ∉ reportHandles tag old) (gone : ∀ i ∈ reportHandles tag old,i ∈ pool)
    (allow : ∀ r ∈ born,∀ a ∈ r.arcs,tag a.point ∈ pool) (U : Finset ℕ) (past : List ℝ)
    (track : s.endpoints=(Addressed.run (degree j) past).ret) (room : past.length+(endpointStream born).length≤2^(j+6)) :
    let g := degree j
    let ids := reportHandles tag old
    let xs := endpointStream born
    let next := xs.reverse++past
    let z := transact hp point tag g s ids born
    let fee := 6*rate hp (2*j^4)+60
    let M := hp.factor*(D (j^4)+1)
    touchedNodes g past xs ⊆ U → (∀ u ∈ (Addressed.run g next).ret.root.labels,u ∈ U) →
      z.ret.endpoints=(Addressed.run g next).ret ∧
      z.time+bank hp (2*j^4) U z.ret.db+clock hp j past ≤ bank hp (2*j^4) U s.db+clock hp j next+
        born.length*(20*j+9)+(ids.length+(reportHandles tag born).length)*fee+6+(tested hp point tag g s ids born).length*M := by
  let g := degree j
  let cap := 2*j^4
  let xs := endpointStream born
  let ids := reportHandles tag old
  let next := xs.reverse++past
  let k := keys hp g point s xs
  let z := transact hp point tag g s ids born
  dsimp only
  intro slots support
  have legal (x) (hx : x ∈ xs) : x ∈ Icc (-1) 1 := by
    obtain ⟨r,_,m⟩ := List.mem_flatMap.mp hx
    rcases List.mem_cons.mp m with rfl|only
    · exact encode_bounded _
    · obtain rfl := List.mem_singleton.mp only; exact encode_bounded _
  have ⟨tree,keyBill⟩ := keys_work hj s repr v.fields few.1 apart separate past xs track room legal U slots
  change k.ret.endpoints=(Addressed.run g next).ret at tree
  have install := installation_work hj mono hp point tag s v repr.bounded bs cs part nextPart few ticket ticket' pool scope inj frame old born pub prior now off gone allow U (fun u hu => support u (tree ▸ hu))
  obtain ⟨mv,_,added,_,_⟩ := keys_sound (epoch_parameters hj).1 hp point s v pool scope xs
  have keysBound : k.ret.endpoints.root.forget.keys.length≤2^(j+6) := by
    rw [tree,(Addressed.run_ok (epoch_parameters hj).1 next).2]
    apply (Cached.Root.run_size (epoch_parameters hj).1 next).trans
    simpa only [next,List.length_append,List.length_reverse,Nat.add_comm] using room
  have seen (r) (hr : r ∈ born) := And.intro ((added _).mpr (.inl (List.mem_flatMap.mpr ⟨r,hr,List.mem_cons_self⟩)))
    ((added _).mpr (.inl (List.mem_flatMap.mpr ⟨r,hr,List.mem_cons_of_mem _ List.mem_cons_self⟩)))
  have scans := search_overhead hj k.ret mv.tree mv.fields keysBound tag born seen
  have geo (r) (hr : r ∈ born) : ∃ B,r.Good B := by
    obtain ⟨B,_,valid,_⟩ := (catalogs_spec cs nextPart).1 r (now r (List.mem_append_right _ hr)); exact ⟨B,valid⟩
  have endpt := (transact_sound (epoch_parameters hj).1 hp point tag s v pool scope inj ids born gone allow geo).2.2.1
  refine ⟨endpt.trans tree,?_⟩
  let length := ids.length+(reportHandles tag born).length
  let K := rate hp cap
  let forcedBill := (tested hp point tag g s ids born).length*(hp.factor*(D (j^4)+1))
  change z.time+bank hp cap U z.ret.db≤k.time+bank hp cap U k.ret.db+
    (born.map (fun r => (location k.ret (encode r.range.lo) (encode r.range.hi)).time+3*r.arcs.length+4)).sum+
    4*born.length+ids.length+5+length*(6*K+55)+forcedBill at install
  change k.time+bank hp cap U k.ret.db+clock hp j past≤bank hp cap U s.db+clock hp j next+1 at keyBill
  change z.time+bank hp cap U z.ret.db+clock hp j past≤bank hp cap U s.db+clock hp j next+born.length*(20*j+9)+length*(6*K+60)+6+forcedBill
  have extra : 3*(reportHandles tag born).length+ids.length≤5*length := by dsimp [length]; omega
  rw [show 6*K+60=6*K+55+5 by omega,Nat.mul_add length,show 20*j+9=20*j+5+4 by omega,Nat.mul_add born.length]
  omega

end DCH.IntervalTree.Maintenance
