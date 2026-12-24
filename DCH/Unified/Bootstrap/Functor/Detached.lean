module

public import DCH.Unified.Bootstrap.Functor.Reload
public import DCH.Unified.Bootstrap.Functor.Start
import Mathlib.Tactic

/-! During doubling the scan list remains a disjoint, immutable part
of the frame. The attached directory node belongs to the original frame. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


variable {h old owned frame scan : Rows 12} {r a n : ℕ}

theorem Preserved.trans {b : Rows 12} (left : Preserved a old b) (right : Preserved a b owned)
    (mem : a ∈ b.keys) : Preserved a old owned := by
  obtain ⟨w, rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
  intro x y rx ry
  obtain ⟨a, b, c, d⟩ := left x w rx rd
  obtain ⟨e, f, g, h⟩ := right w y rd ry
  exact ⟨e.trans a, f.trans b, g.trans c, h.trans d⟩

theorem Preserved.refl (a : ℕ) (b : Rows 12) : Preserved a b b := by
  intro x y rx ry
  obtain rfl := Option.some.inj (rx.symm.trans ry)
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem Active.mem (ok : Active J S cp u n amount h r a owned) : a ∈ owned.keys := by
  obtain ⟨_, _, _, _, eq, _⟩ := ok
  rw [eq, PolyNavAlloc.rows_keys_insert]
  exact Finset.mem_insert_self ..

theorem Active.node (ok : Active J S cp u n amount h r a owned)
    (heap : h = owned ∪ frame) : Attached frame r a := by
  obtain ⟨⟨w, rd, one, two⟩, _, _, _, _, miss, _⟩ := ok
  rw [heap, Finmap.lookup_union_right (mt Finmap.mem_keys.mpr miss)] at rd
  exact ⟨w, rd, one, two⟩

theorem Attached.append_left (link : Attached frame r a) (d : owned.Disjoint frame) :
    Attached (owned ∪ frame) r a := by
  obtain ⟨w, rd, one, two⟩ := link
  have out : r ∉ owned := fun mem => d r mem (Finmap.mem_of_lookup_eq_some rd)
  exact ⟨w, by rw [Finmap.lookup_union_right out, rd], one, two⟩

theorem Active.reframe (ok : Active J S cp u n amount h r a owned)
    {h' : Rows 12} (link : Attached h' r a) : Active J S cp u n amount h' r a owned :=
  ⟨link, ok.2⟩

theorem Active.detach (ok : Active J S cp u n amount h r a owned)
    (link : Attached frame r a) (eq : h = owned ∪ (scan ∪ frame))
    (d : owned.Disjoint (scan ∪ frame)) (sep : scan.Disjoint frame) :
    h = scan ∪ (owned ∪ frame) ∧ scan.Disjoint (owned ∪ frame) ∧
      owned.Disjoint frame ∧ Active J S cp u n amount (owned ∪ frame) r a owned := by
  obtain ⟨ds, df⟩ := rows_disjoint_union_right.mp d
  exact ⟨by rw [eq, ← rows_union_assoc, rows_union_comm ds, rows_union_assoc],
    rows_disjoint_union_right.mpr ⟨rows_disjoint_comm ds, sep⟩, df,
    ok.reframe (Attached.append_left link df)⟩

theorem Active.bound (ok : Active J S cp u n amount h r a owned)
    {cap : ℕ} (enough : u.data.count ≤ cap) (level : 2^j ≤ 2^256 + cap) :
    owned.keys.card ≤ residentSpace J S * (1 + cap) := by
  obtain ⟨_, _, row, _, split, _, _, _, x, cab, xs, pack, rfl, _, _⟩ := ok
  rw [Image.data, ← rows_union_assoc] at split
  exact FunctorEpoch.space_at split level enough
    (by rw [pack.footprint, List.toFinset_card_of_nodup pack.distinct, pack.chain.length])
    pack.primary.linear pack.toValid.navigation_space

def After (J : PhysJoinDelete M) (S : PhysSecondary hp X) (cp r a : ℕ) (old frame : Rows 12)
    (u : Phase M hp j) (amount : ℕ) (h : Rows 12) :=
  ∃ owned, h = owned ∪ frame ∧ owned.Disjoint frame ∧
    Active J S cp u u.data.count amount h r a owned ∧ Preserved a old owned

theorem after_framed (link : Attached frame r a) (sep : scan.Disjoint frame)
    (eq : n = 2^j) {peak : ℕ}
    (large : residentSpace J S * (1 + 2*n) + (scan.keys.card + frame.keys.card) ≤ peak) :
    Reload.Framed (After (j := j) J S cp r a old (scan ∪ frame))
      (After J S cp r a old frame) scan peak := by
  rintro q price h ⟨b, heap, d, ok, keep⟩
  obtain ⟨out, ds, df, post⟩ := ok.detach link heap d sep
  refine ⟨?_, _, out, ds, b, rfl, df, post, keep⟩
  have fits : q.data.count ≤ 2*n := by
    rw [eq, Nat.mul_comm, ← pow_succ]
    exact q.data.frame.epoch.capacity
  have size := ok.bound fits (by omega)
  rw [heap, rows_union_card d, rows_union_card sep]
  exact (Nat.add_le_add_right size _).trans large

end DCH.Unified.Bootstrap.Functor
