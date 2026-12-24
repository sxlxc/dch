module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanFootprint
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap Split)
open scoped Classical

open GuardWindowBridge Schedule DisjointCoreBack
variable {g h f : Heap} {xs : List ℕ} {events prior : List Event}

/-- Isolate exactly the ticket rows. The list tail is allowed to point
into the older log. Dividers remain live in the other component. -/
theorem Contact.Log.prefix_split (log : Contact.Log h (events ++ prior))
    (reg : Region h f (events.map Event.slot ++ xs)) :
    ∃ rest, Split h (Emit.eventHeap events) rest ∧ Region rest f xs := by
  obtain ⟨rest,slots,keep⟩ := reg.partition
  obtain ⟨part,sp,keys⟩ := slots.split
  have eq : part = Emit.eventHeap events := by
    apply Finmap.ext_lookup
    intro i
    have mem : i ∈ part ↔ i ∈ Emit.eventHeap events := by
      rw [←Finmap.mem_keys,keys,←Finmap.mem_keys,Emit.event_keys]
    by_cases m : i ∈ part
    · obtain ⟨a,ma,rfl,read⟩ := Emit.event_read i (mem.mp m)
      obtain ⟨_,lk⟩ := Finmap.mem_iff.mp m
      have known := log.live a (List.mem_append_left _ ma)
      rw [lk,read,Option.some.inj ((sp.read lk).symm.trans known)]
    rw [Finmap.lookup_eq_none.mpr m,Finmap.lookup_eq_none.mpr (mt mem.mpr m)]
  exact ⟨rest,eq ▸ sp,keep⟩

namespace Refine
theorem event_rows_perm (events : List Event) :
    (events.flatMap eventRows).Perm (events.map Event.slot ++ dividers events) := by
  induction events with
  | nil => exact .refl _
  | cons e events ih =>
    apply List.perm_iff_count.mpr
    intro i
    have eq := ih.count_eq i
    simp only [List.flatMap_cons,eventRows,List.map_cons,dividers,List.count_append,List.count_cons,
      List.count_nil] at eq ⊢
    omega

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {x : Data} {base : Heap} {loc : Point → Loc} {limit : ℕ}
  {jobs : List (Job S T H)} {done : List SiteData} {input initial : Triple}
  {W : EdgeWindows S (discretize T H)} {fees : List ℕ}

theorem Visit.events_split (seen : Visit x sd τ h loc limit W initial jobs [] prior input [] done events fees)
    (init : ScanFrame base initial jobs [] prior) :
    ∃ fresh batch rest, events = fresh ++ prior ∧
      Split input.heap (Emit.eventHeap fresh) rest ∧
      Region rest base (dividers fresh ++ batch ++ done.flatMap SiteData.ids) ∧
      2 * batch.length = 5 * fresh.length ∧
      (dividers fresh).Nodup ∧ (fresh.map Event.slot).Disjoint (dividers fresh) ∧
      (∀ i ∈ dividers fresh, i ∈ rest) ∧
      ∃ phy, Region rest phy (batch ++ done.flatMap SiteData.ids) ∧
        Region phy base (dividers fresh) ∧ ∀ item ∈ fresh, DividerAt h phy item := by
  obtain ⟨frame,ids,grow,_,pre,fresh,batch,rfl,perm,len,read⟩ := seen.inventory init
  have all := pre.region.compose grow
  simp only [footprint,List.map_nil,List.nil_append,List.flatMap_nil] at all
  have live : Region input.heap base
      (fresh.map Event.slot ++ (dividers fresh ++ batch ++ done.flatMap SiteData.ids)) := by
    apply all.perm
    apply List.perm_iff_count.mpr
    intro i
    simp only [List.count_append,perm.count_eq i,(event_rows_perm fresh).count_eq i]
    omega
  obtain ⟨rest,split,rows⟩ := (pre.2.2.mono pre.region.keep).prefix_split live
  have uniq := List.nodup_append.mp live.unique
  have inside (i) (m : i ∈ dividers fresh) : i ∈ dividers fresh ++ batch ++ done.flatMap SiteData.ids :=
    List.mem_append_left _ (List.mem_append_left _ m)
  have grouped := rows
  rw [List.append_assoc] at grouped
  obtain ⟨phy,sites,extra⟩ := grouped.move.partition
  refine ⟨fresh,batch,rest,rfl,split,rows,len,
    (List.nodup_append.mp (List.nodup_append.mp rows.unique).1).1,
    fun _ m n => uniq.2.2 _ m _ (inside _ n) rfl,fun i m => (rows.domain i).mpr (.inl (inside _ m)),
    phy,sites,extra,?_⟩
  intro item mem
  have key : item.query.sep ∈ phy := (extra.domain _).mpr (.inl (List.mem_map_of_mem mem))
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp key
  apply ((read _ mem).mono pre.region.keep).move
  exact rd.trans ((swapSplit split).read (sites.keep _ _ rd)).symm

end Refine
end DCH.Unified.Merger.TwoPhaseEngine
