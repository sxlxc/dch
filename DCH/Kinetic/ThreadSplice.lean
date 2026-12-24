module

public import DCH.Kinetic.Threaded

/-! Replacing a leaf writes new consecutive private addresses and a single
old forward link. Every other previously active record retains its address. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic.Threaded

open ChainTree Merger Cslib.Algorithms.Lean

def Bound (xs : List Tag) (n : ℕ) := ∀ a ∈ xs, a.name < n

theorem tags_range (xs : List Point) (base : ℕ) {b : Tag} (hb : b ∈ tags base xs) :
    base ≤ b.name ∧ b.name < base+xs.length := by
  have mem := List.mem_map_of_mem (f := Tag.name) hb
  simpa [tags_names] using mem

theorem tags_distinct (xs : List Point) (base : ℕ) : ((tags base xs).map Tag.name).Nodup := by
  rw [tags_names]; exact List.nodup_range'

theorem cover_splice {l r : List Tag} {v : Tag} {base} (nd : ((l++v::r).map Tag.name).Nodup)
    (cap : Bound (l++v::r) base) (xs : List Point) :
    let result := l++tags base xs++r
    (result.map Tag.name).Nodup ∧ Bound result (base+xs.length) := by
  let fresh := tags base xs
  have left (a) (ha : a ∈ l) := cap a (List.mem_append_left _ ha)
  have right (a) (ha : a ∈ r) := cap a (List.mem_append_right _ (List.mem_cons_of_mem _ ha))
  have old := List.nodup_append.mp (by simpa using nd : (l.map Tag.name++(v.name::r.map Tag.name)).Nodup)
  have oldr := List.nodup_cons.mp old.2.1
  have sep₁ : ∀ a ∈ l.map Tag.name, ∀ b ∈ fresh.map Tag.name, a ≠ b := by
    rintro _ ha _ hb
    obtain ⟨a,am,rfl⟩ := List.mem_map.mp ha
    obtain ⟨b,bm,rfl⟩ := List.mem_map.mp hb
    exact (lt_of_lt_of_le (left _ am) (tags_range xs base bm).1).ne
  have sep₂ : ∀ a ∈ (l++fresh).map Tag.name, ∀ b ∈ r.map Tag.name, a ≠ b := by
    intro i hi j hj
    rw [List.map_append] at hi
    rcases List.mem_append.mp hi with hi | hi
    · exact old.2.2 i hi j (List.mem_cons_of_mem _ hj)
    · obtain ⟨a,am,rfl⟩ := List.mem_map.mp hi
      obtain ⟨b,bm,rfl⟩ := List.mem_map.mp hj
      exact (lt_of_lt_of_le (right _ bm) (tags_range xs base am).1).ne'
  refine ⟨?_,?_⟩
  · change (((l++fresh)++r).map Tag.name).Nodup
    rw [List.map_append,List.nodup_append]
    refine ⟨?_,oldr.2,sep₂⟩
    rw [List.map_append,List.nodup_append]
    exact ⟨old.1,tags_distinct xs base,sep₁⟩
  · intro a ha
    rcases List.mem_append.mp ha with part | fromR
    · rcases List.mem_append.mp part with fromL | new
      · exact (left _ fromL).trans_le (Nat.le_add_right ..)
      · exact (tags_range xs base new).2
    · exact (right _ fromR).trans_le (Nat.le_add_right ..)

def spliceHeap (h : Heap) (left : Option Tag) (fresh : List Tag) (right : Option Tag) : Heap :=
  redirect (install h fresh right) left (fresh.head?.or right)

theorem splice_links {h : Heap} {l r : List Tag} {v : Tag} {base}
    (ok : Follows h (l++v::r) none) (nd : ((l++v::r).map Tag.name).Nodup)
    (cap : Bound (l++v::r) base) (xs : List Point) :
    let fresh := tags base xs
    Follows (spliceHeap h l.getLast? fresh r.head?) (l++fresh++r) none := by
  let fresh := tags base xs
  let installedHeap := install h fresh r.head?
  let target := fresh.head?.or r.head?
  have data := (follows_append ..).mp ok
  have old := List.nodup_append.mp (by simpa using nd : (l.map Tag.name++(v.name::r.map Tag.name)).Nodup)
  have unc (p) (hp : p ∈ l++v::r) : installedHeap p.name = h p.name := by
    apply install_other
    intro bad
    obtain ⟨a,mem,eq⟩ := List.mem_map.mp bad
    have := (tags_range xs base mem).1
    have := cap p hp
    omega
  have L : Follows installedHeap l (some v) :=
    follows_congr data.1 (fun p hp => unc p (List.mem_append_left _ hp))
  have R : Follows installedHeap r none :=
    follows_congr data.2.2 (fun p hp => unc p (List.mem_append_right _ (List.mem_cons_of_mem _ hp)))
  have left := redirect_ok target L old.1
  have apart (p) (hp : p ∈ r) : ∀ q ∈ l.getLast?, p.name ≠ q.name := by
    intro q hq
    exact (old.2.2 _ (List.mem_map_of_mem (List.mem_of_mem_getLast? hq)) _
      (List.mem_cons_of_mem _ (List.mem_map_of_mem hp))).symm
  have afterR := follows_congr R (fun p hp => redirect_other installedHeap l.getLast? target p (apart p hp))
  have afterNew := follows_congr (installed h fresh r.head? (tags_distinct xs base)) (fun p hp =>
    redirect_other installedHeap l.getLast? target p (fun q hq =>
      ((cap q (List.mem_append_left _ (List.mem_of_mem_getLast? hq))).trans_le (tags_range xs base hp).1).ne'))
  change Follows (redirect installedHeap l.getLast? target) (l++fresh++r) none
  rw [List.append_assoc,follows_append,follows_append]
  exact ⟨by simpa [target,List.head?_append] using left,by simpa using afterNew,afterR⟩

end DCH.Kinetic.Threaded
