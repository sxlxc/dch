module

public import DCH.Kinetic.SlotCursor

/-! Insertion during a fixed epoch. Only full rank buckets are read.
Consumed primary pointers are cleared, and the joined block is published
in the first available leaf before the next operation. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean Tournament

structure Layer {H D} (K : Type) (A : Instance H D) (t : ℝ) (h : ℕ) where
  ranks : Buckets (Route h)
  free : List (Route h)
  blocks : Cache K h
  secondary : Snapshot A (some t) h
  /-- Address fields of the representative cache, zipped with its payload. -/
  refs : Cache (Option ℕ) h

def Layer.putBlock {K h} (P : Primary K) (c : Cache K h) (rs : List (Route h)) (r : Route h) (k : K) :
    TimeM ℕ (Cache K h) := do
  let cleared ← c.install (fun _ => P.empty) rs
  cleared.put r k

theorem Layer.putBlock_spec {K h} (P : Primary K) (c : Cache K h) (rs : List (Route h)) (r : Route h) (k : K) :
    let out := putBlock P c rs r k
    (∀ j, out.ret.get j = if j=r then k else if j ∈ rs then P.empty else c.get j) ∧
      out.time = (3*h+1)*(rs.length+1) := by
  obtain ⟨hv,ht⟩ := c.install_spec (fun _ => P.empty) rs
  simp only [putBlock,TimeM.time_bind,TimeM.ret_bind,Cache.get_put,hv,Cache.put_time,ht,Nat.mul_add,Nat.mul_one,
    true_and,implies_true]

def Layer.insert {K H D h} {A : Instance H D} {t : ℝ} (P : Primary K) (g : ℕ) (s : Layer K A t h)
    (a : Point) : TimeM ℕ (Option (Layer K A t h)) :=
  let leaf := P.singleton a
  let c := readCarry P g s.blocks leaf.ret s.ranks
  let p := c.selection
  match p.retired++s.free with
  | [] => ⟨none,leaf.time+c.time+p.retired.length+1⟩
  | r::avail =>
    let blocks := putBlock P s.blocks p.retired r c.entry
    let publish := s.secondary.publish P p.retired r c.entry
    let refs := cursorPut s.refs p.retired r (cursorName P c.entry t)
    ⟨some ⟨p.finish r,avail,blocks.ret,publish.1,refs⟩,
     leaf.time+c.time+p.retired.length+p.levels+2+blocks.time+publish.2⟩

theorem layout {K h} (P : Primary K) (g : ℕ) (get : Route h → K) (x : K) (bs : Buckets (Route h)) :
    let c := carry P g x (rankData get bs)
    let p := plan g bs
    c.buckets = List.replicate p.levels [] ++ (c.entry::p.first.map get)::rankData get p.tail := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    simp only [carry,rankData,List.map_cons,plan,List.length_map]
    split
    · rfl
    · simpa [rankData,List.replicate_succ] using congrArg ([] :: ·) (ih (group P (x::b.map get)).ret)

theorem ranks_congr {ι K} (f g : ι → K) (bs : Buckets ι) (same : ∀ i ∈ bs.flatten, f i = g i) :
    rankData f bs = rankData g bs := by
  apply List.map_congr_left
  intro b hb; exact List.map_congr_left (fun i hi => same i (List.mem_flatten.mpr ⟨b,hb,hi⟩))

theorem finish_valid {K h} (P : Primary K) (g : ℕ) (c : Cache K h) (a : K) (bs : Buckets (Route h))
    (free : List (Route h)) (nd : (bs.flatten++free).Nodup) (r : Route h) (unused : List (Route h))
    (pick : (plan g bs).retired++free = r::unused) :
    let z := carry P g a (rankData c.get bs)
    let p := plan g bs
    let out := (Layer.putBlock P c p.retired r z.entry).ret
    rankData out.get (p.finish r) = z.buckets ∧ ((p.finish r).flatten++unused).Nodup := by
  let z := carry P g a (rankData c.get bs)
  let p := plan g bs
  let out := (Layer.putBlock P c p.retired r z.entry).ret
  let kept := p.first++p.tail.flatten
  have backwards : bs.flatten = p.retired++kept := by simpa [p,kept,List.append_assoc] using plan_partition g bs
  have fnd := (allocate_partition g bs free r unused pick).nodup_iff.mpr nd
  have final : ((r::kept)++unused).Nodup := (flatten_finish p r) ▸ fnd
  have old : ((p.retired++kept)++free).Nodup := backwards ▸ nd
  have keep (i : Route h) (hi : i ∈ kept) : out.get i = c.get i := by
    have seen : i ∉ p.retired := fun hm =>
      (List.nodup_append.mp (List.nodup_append.mp old).1).2.2 i hm i hi rfl
    have ne : i ≠ r := by rintro rfl; exact (List.nodup_cons.mp (List.nodup_append.mp final).1).1 hi
    exact (Layer.putBlock_spec P c p.retired r z.entry).1 i |>.trans (by simp [ne,seen])
  have own : out.get r = z.entry := by simpa using (Layer.putBlock_spec P c p.retired r z.entry).1 r
  have first : p.first.map out.get = p.first.map c.get := List.map_congr_left (fun i hi => keep i (by simp [kept,hi]))
  have tail : rankData out.get p.tail = rankData c.get p.tail := ranks_congr _ _ _ (fun i hi => keep i (by simp [kept,hi]))
  refine ⟨?_,fnd⟩
  change rankData out.get (p.finish r) = z.buckets
  have eq := layout P g c.get a bs
  change z.buckets = List.replicate p.levels [] ++ (z.entry::p.first.map c.get)::rankData c.get p.tail at eq
  rw [eq]; simp only [rankData,Plan.finish,List.map_append,List.map_replicate,List.map_nil,List.map_cons,own,first]
  change List.replicate p.levels [] ++ (z.entry::p.first.map c.get)::rankData out.get p.tail = _
  rw [tail]; rfl

end DCH.Kinetic
