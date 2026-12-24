module

public import DCH.Unified.Bootstrap.Functor.PublishSlots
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



theorem FinalCarry.tidy (final : FinalCarry a site e part m) (ok : Valid J cp u x amount)
    (iss : Issued J u x p ts dir t) (loc : Located u x p dir site)
    (ins : Installed J (u.book.intern p).ret dir.tkAddr part.markedRows part.target y v c cs)
    (clean : Rows 12) : Tidy (posted m part v clean) := by
  obtain ⟨_, _, _, _, _, _, _, header⟩ := final.head ok iss loc v
  have res := seed_reservation a site
  refine ⟨header, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨r, rd⟩ := Finmap.mem_iff.mp (ok.bucket_mem hi)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, blank⟩ := final.bucket ok loc v hi rd
    exact blank
  · intro w hw
    change w ∈ (published x.layout v).flatten at hw
    rw [published_flatten] at hw
    change BlankFrom (publishedRows m part v) 9 w.addr
    rcases List.mem_cons.mp hw with eq | mem
    · subst w
      rw [show v.addr = scratchAddr J a.v from ins.address]
      intro r rd k hk
      obtain rfl := Option.some.inj (rd.symm.trans (final.entry v))
      have eq : k = 9 := by omega
      subst k; rfl
    · have old : w ∈ x.layout.ranks.flatten := by
        rw [cut_ranks x.layout.ranks, List.flatten_append]
        exact List.mem_append_right _ mem
      have key : w.addr ∈ x.layout.metadata := by
        rw [← Finmap.mem_keys, ok.primary.keys, Layout.spine]
        exact List.mem_toFinset.mpr (.tail _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map_of_mem old)))))
      obtain ⟨r, rd⟩ := Finmap.mem_iff.mp key
      obtain ⟨row, read, keep⟩ := final.kept ok loc v _ mem _ rd
      intro z rz k hk
      obtain rfl := Option.some.inj (rz.symm.trans read)
      have eq : k = 9 := by omega
      subst k
      exact (keep _ (by decide)).trans (ok.tidy.slots w old _ rd _ hk)
  · intro i hi
    change BlankFrom (publishedRows m part v) 3 i
    rcases List.mem_cons.mp hi with rfl | mem
    · intro r rd k hk
      rw [final.tail ok loc (by simp [region, suffixKeys, stationary]) res.apart, res.scan] at rd
      obtain rfl := Option.some.inj rd
      fin_cases k <;> first | rfl | trivial
    · obtain ⟨ne, key⟩ := ok.old_scan.2 i mem
      obtain ⟨r, rd⟩ := Finmap.mem_iff.mp key
      intro row read k hk
      rw [final.tail ok loc (by simp [region, suffixKeys, stationary, mem])
        (fun e => res.dest (e ▸ key))] at read
      have old := ok.tidy.scan _ mem _ rd k hk
      have off : Fin.castAdd 2 k ≠ (2 : Fin 12) := by
        intro e; have := congrArg Fin.val e; simp at this; omega
      rcases res.other i (loc.header.symm ▸ ne) _ rd with hit | hit
      · rw [Option.some.inj (read.symm.trans hit), old]
      · rw [Option.some.inj (read.symm.trans hit), Function.update_of_ne off, old]

end DCH.Unified.Bootstrap.Functor
