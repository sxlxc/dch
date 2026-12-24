module
public import DCH.Unified.Merger.SpineFront.PacketFields
import Mathlib.Tactic

/-! New locators have distinct blank incident records. Retargeting their shortcut field preserves this allocation invariant. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name Mem volume)
open ArchivePath CutList TaggedLane SymbolicApply IncidentLane
open scoped Classical

def PacketChart (h : Heap) (vs : List Loc) :=
  ∃ ys : List (Loc × IncidentRec), (ys.map (fun z => z.2.addr)).Nodup ∧
    ∀ v ∈ vs, ∃ u idx, (u,idx) ∈ ys ∧ u.addr = v.addr ∧
      (∃ r, h.lookup v.addr = some r ∧ r 6 = .ptr idx.addr) ∧
      h.lookup idx.addr = some (incidentRow (.blank idx.addr))

variable {s : Mem} {p : Word} {f g h k : Heap} {vs : List Loc} {ads : List ℕ}
  {ys : List (Loc × IncidentRec)} {x : Data} {lo hi pivot : Loc}

theorem packet_chart (a : PatchAccess s f vs ads) (bk : Book s.heap g p ys)
    (order : ys.map Prod.fst = vs.reverse) (blank : ∀ z ∈ ys, z.2 = IncidentRec.blank z.2.addr)
    (written : Committed g h (winnerWord x lo pivot hi) (packed vs ads)) (part : Split h k f)
    (sub : ∀ i ∈ f, i ∈ s.heap) :
    PacketChart k ((packed vs ads).map (assigned x lo pivot hi)) := by
  have base := fun (z : Loc × IncidentRec) (m : z ∈ ys) => vacant_read a.vacant
    (show z.1 ∈ vs from List.mem_reverse.mp (by rw [←order];exact List.mem_map_of_mem m))
  refine ⟨ys,bk.distinct.1,?_⟩
  intro v mv
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mv
  obtain ⟨q,mq,_,_,eq⟩ := packed_mem mw
  have same : w.addr = q.addr := by rw [eq]
  obtain ⟨⟨q',idx⟩,m,e⟩ := List.mem_map.mp (show q ∈ ys.map Prod.fst by
    rw [order];exact List.mem_reverse.mpr mq)
  change q' = q at e
  subst q'
  obtain ⟨⟨r,lk,ptr,_⟩,read⟩ := bk.indexed base m
  have fresh := book_out bk m
  have off : idx.addr ∉ (packed vs ads).map Loc.addr := by
    rw [(packed_maps a.len).1]
    intro hit
    obtain ⟨u,mu,key⟩ := List.mem_map.mp hit
    obtain ⟨_,rd,_⟩ := vacant_read a.vacant mu
    exact fresh (key ▸ Finmap.mem_of_lookup_eq_some rd)
  have last := written.locs _ mw
  rw [same] at last
  obtain ⟨_,get,put⟩ := last
  cases Option.some.inj (get.symm.trans lk)
  refine ⟨q,idx,m,same.symm,?_,?_⟩
  · change ∃ r, k.lookup w.addr = some r ∧ r 6 = .ptr idx.addr
    rw [same]
    exact ⟨_,unframe part put (a.locOut _ mq),(Function.update_of_ne (by decide : (6 : Fin 10) ≠ 7) ..).trans ptr⟩
  have source := unframe part ((written.away _ off).trans read) (fun n => fresh (sub _ n))
  exact source.trans (congrArg (fun u => some (incidentRow u)) (blank _ m))

theorem PacketChart.unique {v w : Loc} {r q : Row} (chart : PacketChart h vs)
    (mv : v ∈ vs) (mw : w ∈ vs)
    (rd : h.lookup v.addr = some r) (lk : h.lookup w.addr = some q)
    (eq : r 6 = q 6) : v.addr = w.addr := by
  obtain ⟨ys,nd,each⟩ := chart
  obtain ⟨a,i,m,e,⟨_,read,u⟩,_⟩ := each v mv
  obtain ⟨c,j,n,f,⟨_,read',u'⟩,_⟩ := each w mw
  cases Option.some.inj (read.symm.trans rd)
  cases Option.some.inj (read'.symm.trans lk)
  have key := Word.ptr.inj (u.symm.trans (eq.trans u'))
  have both := List.inj_on_of_nodup_map nd m n key
  cases both
  exact e.symm.trans f

end DCH.Unified.Merger.SpineFront
