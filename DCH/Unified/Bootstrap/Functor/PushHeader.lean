module

public import DCH.Unified.Bootstrap.Functor.ScanPush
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

variable {p : Point} {t : Mem J S} {out f m : Rows 12}
  {site : AddSite x.layout.metadata ts (newAddr u dir p)}
  {a : Seed J (u.book.intern p).ret dir.tkAddr j u.data.frame.fresh p ts x.layout.metadata
    (x.layout.owned ∪ (x.rest ∪ f)) s}
  {pre todo : List (List (Slot j))} {used todoIds : List ℕ}

variable {e : u.data.frame.Addition p} {v : Slot j} {y : AddStore J}
  {part : AddPartition J e site (consumed x.layout.ranks) (x.rest ∪ f) a}



theorem FinalCarry.head (final : FinalCarry a site e part m) (ok : Valid J cp u x amount)
    (iss : Issued J u x p ts dir t) (loc : Located u x p dir site) (v : Slot j) :
    ∃ w, (publishedRows m part v).lookup x.layout.header = some w ∧
      w 0 = .ptr (cellAddr J a.v) ∧
      w 1 = (if site.row 0 = .nil then .ptr (cellAddr J a.v) else site.row 1) ∧
      w 2 = site.row 2 ∧ w 3 = .ptr (scratchAddr J a.v) ∧ w 4 = .nil ∧
      BlankFrom (publishedRows m part v) 5 x.layout.header := by
  obtain ⟨stop, last, outside, skip, _⟩ := loc.control ok
  obtain ⟨w, read, h0, h1, rest⟩ := (seed_reservation a site).head (loc.backIndex_eq ok iss).2
  have rd := final.read_control (i := site.header) (by simp [controls, loc.header])
  rw [clearedAt, ite_eq_right skip, read] at rd
  have post : (publishedRows m part v).lookup site.header = some
      (Function.update w 3 (.ptr (scratchAddr J a.v))) :=
    write_header (fun e => outside (e.symm ▸ stop)) (fun e => outside (e.symm ▸ last))
      part.target.target.hd rd
  rw [loc.header] at post
  refine ⟨_, post, h0, h1, rest 2 (by decide), rfl,
    (rest 4 (by decide)).trans (loc.scan ok (iss.chain loc)).2.2, ?_⟩
  intro r rr i hi
  obtain rfl := Option.some.inj (rr.symm.trans post)
  have old := site.read
  rw [loc.header] at old
  rw [Function.update_of_ne (show Fin.castAdd 2 i ≠ (3 : Fin 12) by intro e; have he := congrArg Fin.val e; simp at he; omega), rest _ (by simpa using (show 2 ≤ i.val by omega))]
  exact ok.tidy.header _ old i hi

theorem Valid.old_scan (ok : Valid J cp u x amount) :
    x.layout.scan.Nodup ∧ ∀ i ∈ x.layout.scan, i ≠ x.layout.header ∧ i ∈ x.layout.metadata := by
  have nd := ok.primary.unique
  simp only [Layout.spine, List.nodup_cons, List.nodup_append, List.nodup_reverse] at nd
  refine ⟨nd.2.2.1, fun i hi => ⟨fun e => nd.1 (List.mem_append_right _ (List.mem_reverse.mpr (e ▸ hi))), ?_⟩⟩
  rw [← Finmap.mem_keys, ok.primary.keys]
  exact List.mem_toFinset.mpr (.tail _ (List.mem_append_right _ (List.mem_reverse.mpr hi)))

theorem FinalCarry.scan (final : FinalCarry a site e part m) (ok : Valid J cp u x amount)
    (iss : Issued J u x p ts dir t) (loc : Located u x p dir site) (v : Slot j) :
    ScanChain (ticketDir (u.book.intern p).ret dir.tkAddr) (publishedRows m part v)
      .nil (.ptr (cellAddr J a.v)) (if site.row 0 = .nil then .ptr (cellAddr J a.v) else site.row 1)
      (p :: x.layout.points) (cellAddr J a.v :: x.layout.scan) := by
  have res := seed_reservation a site
  apply (iss.chain loc).push (anchor := site.anchor) ok.old_scan.1
  · rw [final.tail ok loc (by simp [region, suffixKeys, stationary]) res.apart]
    exact res.scan
  · intro i hi r rd
    obtain ⟨ne, mem⟩ := ok.old_scan.2 i hi
    rw [final.tail ok loc (by simp [region, suffixKeys, stationary, hi]) (fun e => res.dest (e ▸ mem))]
    exact res.back (loc.header.symm ▸ ne) rd

end DCH.Unified.Bootstrap.Functor
