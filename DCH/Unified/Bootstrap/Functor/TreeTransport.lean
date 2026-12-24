module

public import DCH.Unified.Bootstrap.Functor.PointTransport
import Mathlib.Tactic

/-! Ticket rows are free to change their tree metadata and owner marks.
Navigation only needs the coordinates and exponent at each crossing. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}

open IntervalTree Sentinels.Symbolic PolyPage PolyPageOps PolyFleet
open RecordKeys.VerticalPathMachine (nodeId)

theorem move_tree {c addr loExt hiExt pgSlot tickets tickets' owned owned' extents}
    {h : ℕ} {t : RecordKeys.Tree h}
    (ht : TreeAt12 c addr loExt hiExt pgSlot tickets owned extents h t)
    (htk : PointsKept tickets tickets')
    (hnode : ∀ u ∈ treeNodes h t,
      owned'.lookup (addr u) = owned.lookup (addr u) ∧
      owned'.lookup (loExt u) = owned.lookup (loExt u) ∧
      owned'.lookup (hiExt u) = owned.lookup (hiExt u) ∧
      ∀ i ∈ (pgSlot u).rows.keys, owned'.lookup i = owned.lookup i) :
    TreeAt12 c addr loExt hiExt pgSlot tickets' owned' extents h t := by
  induction h with
  | zero =>
    obtain ⟨hn, hpg, hext⟩ := ht
    obtain ⟨h1, h2, h3, _⟩ := hnode t.1 (.head _)
    obtain ⟨row, rd, rest⟩ := hn.hdr
    exact ⟨⟨⟨row, h1.trans rd, rest⟩, move_key (hn.loKey.mono h2) htk,
      move_key (hn.hiKey.mono h3) htk, hn.loNeHi, hn.loNeAddr, hn.hiNeAddr⟩, hpg, hext⟩
  | succ h ih =>
    obtain ⟨hn, har, hext, hpgAt, hpgSub, hch⟩ := ht
    obtain ⟨h1, h2, h3, h4⟩ := hnode t.1 (.head _)
    obtain ⟨row, rd, rest⟩ := hn.hdr
    refine ⟨⟨⟨row, h1.trans rd, rest⟩, move_key (hn.loKey.mono h2) htk,
      move_key (hn.hiKey.mono h3) htk, hn.loNeHi, hn.loNeAddr, hn.hiNeAddr⟩,
      har, hext,
      ⟨move_page hpgAt.tree htk, hpgAt.keys, hpgAt.nodup, hpgAt.spine, hpgAt.head⟩,
      (fun i r rd => (h4 i (Finmap.mem_of_lookup_eq_some rd)).trans (hpgSub i r rd)), fun ch hchMem => ?_⟩
    obtain ⟨hlo, hhi, hsub⟩ := hch ch hchMem
    refine ⟨hlo, hhi, ih hsub (fun u hu => hnode u (.tail _ (List.mem_flatMap.mpr ⟨ch, hchMem, hu⟩)))⟩

theorem move_root {c addr lo hi pg tickets tickets' owned owned' extents rootW root}
    (tree : RootAt12 c addr lo hi pg tickets owned extents rootW root)
    (pts : PointsKept tickets tickets')
    (same : ∀ u ∈ rootNodes root, ∀ i ∈ nodeOwnKeys addr lo hi pg u,
      owned'.lookup i = owned.lookup i) :
    RootAt12 c addr lo hi pg tickets' owned' extents rootW root := by
  cases root with
  | empty => exact tree
  | live k tr =>
    refine ⟨tree.1, move_tree tree.2 pts ?_⟩
    intro u hu
    have hit := same u hu
    refine ⟨hit _ (by simp [nodeOwnKeys]), hit _ (by simp [nodeOwnKeys]),
      hit _ (by simp [nodeOwnKeys]), ?_⟩
    exact fun i mem => hit i (Finset.mem_union_right _ mem)

theorem point_named {ts b rt count pow hd state} (book : TicketRep12 ts b rt count pow hd state)
    {i r} (pt : PointAt12 ts i r) : r.point ∈ b.domain := by
  have id := point_id book pt
  have data := book.ttAt.rows i id
  obtain ⟨w, rd, x, y, _⟩ := pt
  rw [Arena.project_lookup, Barrier.projectN_lookup, rd] at data
  have eq := Option.some.inj data
  have coord : state.d.coord i = r.point :=
    Prod.ext (Word.scalar.inj ((congrFun eq 0).symm.trans x))
      (Word.scalar.inj ((congrFun eq 1).symm.trans y))
  exact coord ▸ book.ttUnique.named i id

theorem Valid.old_line (ok : Valid J cp u x amount) {i : ℕ} (mem : i ∈ Finset.range u.book.next) :
    u.book.decode i ∈ u.book.domain ∧ u.book.tag (u.book.decode i) = i := by
  have pt := (ok.nav.lineBounds i mem).2.2.2.1
  have known : u.book.decode i ∈ u.book.domain := point_named ok.book pt
  obtain ⟨lt, dec⟩ := u.book.named known
  exact ⟨known, ok.nav.bkt.pointInj _ _ ((ok.nav.liveLines _).mpr (Finset.mem_range.mpr lt))
    ((ok.nav.liveLines _).mpr mem) dec⟩

end DCH.Unified.Bootstrap.Functor
