module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanPayload
public import DCH.Unified.Merger.TwoPhaseEngine.RetainedRegion
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {bottom : Word} {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact OracleArray
variable {a b u v out : State} {p d : ColumnRay.Shot} {sl sr : Slice (SiteInput S)}
  {other : Heap} {e f : EdgeEquality S T H} {z z' : Crossing.Contact}
  {events : List GuardWindowBridge.Schedule.Event}
variable {xs : List ℕ} {k : ℕ}

theorem Walked.region (walk : Walked s u l p τ sl k)
    (pre : Region s.heap base (l.site.storage.keys.toList ++ xs))
    (head : l.site.addr ∈ xs) : Region u.heap base (p.site.storage.keys.toList ++ xs) := by
  obtain ⟨f,part,trim⟩ := walk.trimmed
  have addr : p.site.addr = l.site.addr := by
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := trim.update
    rfl
  have rem := pre.pop part
  have live : p.site.addr ∈ xs := addr.symm ▸ head
  have mem := (rem.domain _).mpr (.inl live)
  apply Region.push _ trim.frame
  apply rem.update
  · rw [keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr mem)]
  exact fun i m => Finmap.lookup_insert_of_ne _ fun eq => rem.free _ live (eq ▸ m)

theorem Fork.flag_region (fork : Fork s t j w g n i l r)
    (layout : Layout base s (j::js) done bottom) :
    Region (flagged l r t.heap) base
      (freshRows l r ++ (descriptors j.z ++ (js.map Job.z ++ done).flatMap SiteData.ids)) := by
  obtain ⟨⟨_,part,keys⟩,nd,_⟩ := layout
  obtain ⟨_,_,_,br,_,_,_,_,_,hdr,sp⟩ := id fork
  have old := Region.of_split part keys nd
  simp only [footprint,List.map_cons,List.cons_append,List.flatMap_cons] at old
  have core := (old.parent hdr sp).1
  have fresh := br.allocation.region core
  have keep := fork.flagged_contains core.keep
  apply fresh.update
  · have a := Finmap.mem_of_lookup_eq_some br.left.bound
    have b := Finmap.mem_of_lookup_eq_some br.right.bound
    simp [flagged,keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr a),
      Finset.insert_eq_of_mem (Finmap.mem_keys.mpr b)]
  intro i m
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp m
  exact (keep _ _ rd).trans (fresh.keep _ _ rd).symm

theorem Deleted.region (cut : Deleted (stashHead (reload t b)) a b u l r p d τ sl sr)
    (fork : Fork s t j w g n i l r) (layout : Layout base s (j::js) done bottom)
    (hp : b.heap = flagged l r t.heap) :
    Region u.heap base
      (freshRows p d ++ (descriptors j.z ++ (js.map Job.z ++ done).flatMap SiteData.ids)) := by
  have old := fork.flag_region layout
  rw [←hp,freshRows,List.append_assoc,List.append_assoc] at old
  obtain ⟨mid,_,_,one,two⟩ := cut.both
  obtain ⟨_,_,left⟩ := one.trimmed
  obtain ⟨_,_,right⟩ := two.trimmed
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := left.update
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := right.update
  have fst := one.region old.swap (by simp [Shot.cells])
  rw [←List.append_assoc] at fst
  have snd := two.region fst.swap (by simp [Shot.cells])
  rw [freshRows,List.append_assoc,List.append_assoc]
  have final := snd.swap
  rw [List.append_assoc] at final
  exact final.swap

end DCH.Unified.Merger.TwoPhaseEngine.Refine
