module

public import DCH.Unified.Bootstrap.Functor.Zones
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

variable {b : TicketBook} {tk : ℕ → ℕ} {ts : Rows 12}
  {rt cnt pow hd : Word} {dir : TicketState}
  {d : Controls} {q : Payload j} {l : Tier j} {s : AddStore J}
  {z : Operand} {o c : Rows 12} {cs : List IntervalTree.Sentinels.Symbolic.RecordKeys.Call}

variable {p : Point} {t : Mem J S} {out f : Rows 12}
  {gs rs : List (List (Slot j))} {targets : Finset ℕ}
  {site : AddSite x.layout.metadata ts (newAddr u dir p)}

theorem SafeRow.write (i : Fin 10) {r : Fin 12 → Word} (h : SafeRow targets r)
    {a : ℕ} (inside : a ∈ targets) :
    SafeRow targets (Function.update r (Fin.castAdd 2 i) (.ptr a)) := by
  intro k
  by_cases eq : Fin.castAdd 2 k = Fin.castAdd 2 i
  · rw [eq, Function.update_self]
    exact fun _ ptr => Word.ptr.inj ptr ▸ inside
  · rw [Function.update_of_ne eq]; exact h k

theorem Reserved.safe (res : Reserved s site) (ok : Valid J cp u x amount)
    (loc : Located u x p dir site) (iss : Issued J u x p ts dir t)
    (eq : x.layout.ranks = gs ++ rs)
    (tkIn : ts.keys ⊆ targets) (rows : (pieces rs.flatten).keys ⊆ targets)
    (zone : suffixKeys x.layout (scratchAddr J s) (cellAddr J s) rs.flatten ⊆ targets)
    {i : ℕ} (mem : i ∈ suffixKeys x.layout (scratchAddr J s) (cellAddr J s) rs.flatten)
    {row} (rd : (bookRows s site).lookup i = some row) : SafeRow targets row := by
  simp only [suffixKeys, stationary, Finset.union_subset_iff, Finset.insert_subset_iff] at zone
  simp only [suffixKeys, stationary, Finset.mem_union, Finset.mem_insert] at mem
  by_cases cell : i = cellAddr J s
  · subst i
    obtain rfl := Option.some.inj (rd.symm.trans res.scan)
    have ticket := tkIn (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some site.lookup))
    obtain ⟨w, read, _, _, path⟩ := ok.primary.path
    have hit := site.read
    rw [loc.header] at hit
    obtain rfl := Option.some.inj (read.symm.trans hit)
    have front := front_safe zone.2.2.2
    rw [← path.info.1] at front
    intro k
    fin_cases k <;> simp [pairRow, ChartIndex.Within, ticket]
    exact front
  by_cases dest : i = scratchAddr J s
  · subst i
    obtain rfl := Option.some.inj (rd.symm.trans res.blank)
    simp [SafeRow, ChartIndex.Within]
  have live : i ∈ ids rs.flatten ++ x.layout.scan := by
    rw [List.mem_append, ← List.mem_toFinset (l := ids rs.flatten),
      ← List.mem_toFinset (l := x.layout.scan)]
    tauto
  have whole : i ∈ x.layout.spine.tail := by
    simp only [Layout.spine, eq, List.flatten_append, List.map_append, List.tail_cons,
      List.mem_append, List.mem_reverse]
    rw [ids_eq, List.mem_append] at live
    tauto
  have ne : i ≠ site.header := by
    rw [loc.header]
    exact fun e => (List.nodup_cons.mp ok.primary.unique).1 (e ▸ whole)
  obtain ⟨r, read⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp
    (show i ∈ x.layout.metadata.keys by
      rw [ok.primary.keys]
      exact List.mem_toFinset.mpr (List.mem_of_mem_tail whole)))
  have safe := ok.tail_safe eq (iss.marks.inc.trans tkIn) rows zone.1 zone.2.2.2 live read
  rcases res.other i ne r read with same | changed
  · exact (Option.some.inj (same.symm.trans rd)) ▸ safe
  · exact (Option.some.inj (changed.symm.trans rd)) ▸ safe.write 2 zone.2.1

end DCH.Unified.Bootstrap.Functor
