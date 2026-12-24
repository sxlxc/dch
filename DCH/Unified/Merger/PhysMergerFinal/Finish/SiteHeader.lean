module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SiteRows
import Mathlib.Tactic

/-! The two linked lists supply the exact predecessor and successor words of every physical site header. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate SpineCore DisjointCoreWindow ArchivePath
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

namespace GraphRows
variable {x : Data} {root : ℕ} {h g k : Heap} {i : ℕ} {b d : Bool}
  {z y : SiteData} {s : List SiteData} {r : Row} {ns : List ℕ}
  {tab : IncidentTable} {j : Fin 10} {o : OwnerRec}

open TwoPhaseEngine Indexing

theorem siteRow_clean {p q l t : Word} (rd : h.lookup z.addr = some (siteRow z p q l t))
    (clear : Clear h z) (nd : x.bodyIds.Nodup) (m : z ∈ x.both) :
    (body x h).lookup z.addr = some (siteRow z p q) := by
  rw [site_lookup nd m rd List.mem_cons_self]
  apply congrArg some
  by_cases own : z.owner = none
  · funext j
    fin_cases j <;> simp [siteField,own,siteRow]
  have away (j : Fin 10) : ¬ siteField z z.addr j :=
    fun e => clear_port nd m own ((site_port nd m List.mem_cons_self).mpr e)
  obtain ⟨a,b⟩ := clear own _ rd
  have e : l = .nil := a
  have e' : t = .nil := b
  simp [away,e,e']

theorem positions (sites : Both h ns) (hi : i < ns.length) (lk : h.lookup ns[i] = some r) :
    r 0 = prev ns i ∧ r 1 = next ns i := by
  have shape : ns.take i ++ ns[i] :: ns.drop (i+1) = ns := by
    rw [←List.drop_eq_getElem_cons hi,List.take_append_drop]
  have lo : Walk h 0 ((ns.drop (i+1)).reverse ++ ns[i] :: (ns.take i).reverse) := by
    have low := congrArg List.reverse shape
    rw [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at low
    rw [low]
    exact sites.2
  have up : Walk h 1 (ns.take i ++ ns[i] :: ns.drop (i+1)) := by rw [shape]; exact sites.1
  obtain ⟨_,la,eq⟩ := lo.head
  obtain ⟨_,ra,ne⟩ := up.head
  cases Option.some.inj (la.symm.trans lk)
  cases Option.some.inj (ra.symm.trans lk)
  exact ⟨by simpa [front,prev] using eq,by simpa [front,next,List.head?_drop] using ne⟩

theorem header_at (sites : Both h ((x.archive d).map SiteData.addr))
    (nd : x.bodyIds.Nodup) (hi : i < (x.archive d).length)
    (live : Concrete h (x.archive d)[i]) :
    let ids := (x.archive d).map SiteData.addr
    (body x h).lookup (x.archive d)[i].addr =
      some (siteRow (x.archive d)[i] (prev ids i) (next ids i)) := by
  intro ids
  obtain ⟨p,q,l,t,rd⟩ := live.linked.header
  have read : h.lookup (ids[i]'(by simpa [ids] using hi)) = some (siteRow (x.archive d)[i] p q l t) := by
    have e : ids[i]'(by simpa [ids] using hi) = (x.archive d)[i].addr := by
      dsimp only [ids]
      rw [List.getElem_map]
    exact (congrArg (fun j => h.lookup j) e).trans rd
  obtain ⟨lo,up⟩ := positions sites (i:=i) (by simpa using hi) read
  have e : p = prev ids i := lo
  have f : q = next ids i := up
  rw [←e,←f]
  exact siteRow_clean rd live.clear nd (Log.both (List.getElem_mem hi))
end GraphRows

end DCH.Unified.Merger.PhysMergerFinal.Finish
