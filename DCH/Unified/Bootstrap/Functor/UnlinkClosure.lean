module

public import DCH.Unified.Bootstrap.Functor.UnlinkPath
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


open JoinDelete.Physical (Directory)
variable {v w : Slot j} {p q : Point} {i k : ℕ} {r : Fin 12 → Word} {m rest f : Rows 12}
  {z : Site v p (x.dir.tkAddr (u.book.tag p)) x.layout.metadata x.tickets}


theorem marked_upper {b : TicketBook} {tk : ℕ → ℕ} {ts o : Rows 12} {T keys : Finset ℕ}
    {vs : List (Slot j)} {ps : List Point} {is : List ℕ}
    (slots : Slots12 J b tk keys m vs o)
    (marks : MarkSet b tk ts ps.toFinset vs ps is)
    (clear : NoStrays (ticketDir b tk) ts ps)
    (known : ∀ p ∈ ps, p ∈ b.domain)
    (rows : o.keys ⊆ T) (names : (ids vs).toFinset ⊆ T) (scan : is.toFinset ⊆ T)
    (rd : ts.lookup i = some r) (six : ChartIndex.Within T (r 6)) : Upper T r := by
  intro k hk a ptr
  have high : k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  by_cases mem : i ∈ ps.map (ticketDir b tk).base
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    obtain ⟨w, hit, entry⟩ := marks p (known p hp)
    obtain rfl := Option.some.inj (rd.symm.trans hit)
    rw [ite_eq_left (List.mem_toFinset.mpr hp)] at entry
    obtain ⟨v, hv, live, h7, h8, k, pair, h9⟩ := entry
    have hand := rows (handle_in slots (live_handles.mpr ⟨v, hv, p, live, rfl⟩))
    have slot : v.addr ∈ T := names (by rw [ids_eq]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hv))
    have cell := scan (List.mem_toFinset.mpr (List.of_mem_zip pair).2)
    rcases high with rfl | rfl | rfl | rfl <;> simp [h7, h8, h9] at ptr
    · exact six a ptr
    · exact ptr ▸ hand
    · exact ptr ▸ slot
    · exact ptr ▸ cell
  · obtain ⟨h7, h8, h9⟩ := clear i r rd mem
    rcases high with rfl | rfl | rfl | rfl <;> simp [h7, h8, h9] at ptr
    exact six a ptr

theorem Selected.ticket_closed (sel : Selected u x p v z) (ok : Valid J cp u x amount)
    {T : Finset ℕ} (nav : x.owned.keys ⊆ T) (rows : x.layout.owned.keys ⊆ T)
    (inside : z.meta.keys ⊆ T) : Closed10 T z.cleaned := by
  have inc : z.cleaned.keys ⊆ T := by
    rw [sel.keys.2]; exact Finset.Subset.trans (by rw [Image.owned, Finmap.keys_union]; exact Finset.subset_union_left) nav
  have marks := sel.marks ok
  rw [← sel.survivors ok] at marks
  rw [(sel.unique ok).2, List.toFinset_append, List.toFinset_reverse, Finset.union_subset_iff] at inside
  have names : (ids x.layout.ranks.flatten).toFinset ⊆ T := by
    rw [ids_eq]
    intro i hi
    exact inside.1 (List.mem_toFinset.mpr (.tail _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_toFinset.mp hi)))))
  intro i r rd k a ptr
  by_cases low : k.val < 6
  · exact inc ((sel.book ok).closed6 i r rd ⟨k.val, low⟩ a ptr)
  apply marked_upper (sel.slots ok) marks (sel.no_strays ok)
    (fun _ h => (ok.scan_named (List.mem_filter.mp h).1).2) rows names inside.2 rd _ k (by omega) a ptr
  obtain ⟨w, read⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (sel.keys.2 ▸
    (show i ∈ z.cleaned.keys from Finmap.mem_of_lookup_eq_some rd)))
  obtain ⟨_, hit, eq⟩ := z.preserve i w read
  obtain rfl := Option.some.inj (rd.symm.trans hit)
  rw [eq 6 (by decide) (by decide) (by decide)]
  exact fun _ h => nav (marks_six ok read h)

theorem Selected.inside (sel : Selected u x p v z) (ok : Valid J cp u x amount)
    (heap : x.layout.owned = v.blockRows ∪ (v.chunkRows ∪ rest)) :
    Closed10 (eraseInside z (rest ∪ x.rest)).keys (eraseInside z (rest ∪ x.rest)) := by
  let T := (eraseInside z (rest ∪ x.rest)).keys
  have parts : x.owned.keys ∪ (x.layout.owned.keys ∪ z.meta.keys) ⊆ T := by
    simp only [T, eraseInside, heap, Image.owned, Finmap.keys_union, sel.keys.2,
      Finset.subset_iff, Finset.mem_union]
    tauto
  obtain ⟨nav, rows, inside⟩ := (show x.owned.keys ⊆ T ∧ x.layout.owned.keys ⊆ T ∧ z.meta.keys ⊆ T by
    simpa only [Finset.union_subset_iff] using parts)
  have tickets : z.cleaned.keys ⊆ T := by
    rw [sel.keys.2]; exact Finset.Subset.trans (by rw [Image.owned, Finmap.keys_union]; exact Finset.subset_union_left) nav
  have blocks := slots_closed (sel.slots ok) tickets rows
  have read := sel.closed ok tickets rows inside
  have cleaned := sel.ticket_closed ok nav rows inside
  have restCl := widen ok.rest_closed nav
  rw [heap] at blocks
  have joint := closed10_union blocks (closed10_union cleaned (closed10_union read restCl))
  rw [rows_union_assoc, rows_union_assoc, swap_left (show rest.Disjoint z.cleaned from by
    have d := (rows_disjoint_union_left.mp ok.apart).1
    rw [ok.primary.heap, heap] at d
    simp only [rows_disjoint_union_right] at d
    rw [rows_disjoint_iff_keys, sel.keys.2, ← rows_disjoint_iff_keys]
    exact rows_disjoint_comm d.1.2.2), swap_left (show rest.Disjoint z.meta from by
      have sep := ok.primary.separate
      rw [heap, rows_disjoint_union_left, rows_disjoint_union_left] at sep
      exact fun i hi hm => sep.2.2 i hi (Finmap.mem_keys.mp (Finset.mem_erase.mp
        (sel.keys.1 ▸ Finmap.mem_keys.mpr hm)).2))] at joint
  exact joint

end DCH.Unified.Bootstrap.Functor
