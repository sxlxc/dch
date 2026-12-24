module
public import DCH.Unified.Merger.DisjointCoreCreate.IncidentSite
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Archive SymbolicCreate Bridge Relabel
namespace Incident

variable {x : Data} {b : Bool} {f h g k : Heap} {z : SiteData}
  {ss : List SiteData} {p q v : Loc} {vs : List Loc} {o : OwnerRec}
  {w : Word} (a : Links)

theorem adjacent (e : Consecutive vs p q) :
    Consecutive (vs.map (loc a)) (loc a p) (loc a q) := by
  obtain ⟨l,r,rfl⟩ := e
  exact ⟨l.map (loc a),r.map (loc a),by simp⟩

theorem ownerAt (ok : OwnerAt x z o) : OwnerAt (data a x) (site a z) (owner a o) := by
  obtain ⟨l,r,e,f,g,h,i,j,m,n,u⟩ := ok.lines
  refine ⟨by simp [site,ok.owner],ok.side,by simp [site,ok.empty],
    line a l,line a r,by simp [site,bound,e],by simp [site,bound,f],g,h,congrArg (loc a) i,
    congrArg (loc a) j,congrArg (loc a) m,congrArg (loc a) n,?_,
    adjacent a u.left,adjacent a u.right,u.low,u.high,u.rise⟩
  rw [data,Relabel.data,Relabel.transitions]
  exact List.mem_map_of_mem (f:=Prod.map (loc a) (loc a)) u.mixed

theorem stored {d : BoundRec} (u : d.stored x h) : (bound a d).stored (data a x) h := by
  rw [BoundRec.stored,everything,boundRow_eq]
  refine ⟨List.mem_map_of_mem (f:=loc a) u.1,u.2.1,?_⟩
  intro l m
  obtain ⟨v,e,rfl⟩ := Option.map_eq_some_iff.mp m
  obtain ⟨p,q,r,ha,hb⟩ := u.2.2 _ e
  refine ⟨List.mem_map_of_mem (f:=loc a) p,List.mem_map_of_mem (f:=loc a) q,?_,?_,?_⟩
  · simpa [line,lineRow,Option.map_map,Function.comp_def,loc] using r
  · rcases ha with ⟨nil,la⟩|⟨c,mc,rt,pts⟩
    · refine .inl ⟨nil,?_⟩
      intro w ew
      obtain ⟨z,n,rfl⟩ := Option.map_eq_some_iff.mp ew
      rw [everything];exact List.mem_map_of_mem (la _ n)
    refine .inr ⟨cut a c,?_,rt,?_⟩
    · exact List.map_append.symm ▸ List.mem_map_of_mem mc
    intro w ew
    obtain ⟨z,n,rfl⟩ := Option.map_eq_some_iff.mp ew
    rcases pts _ n with rfl|rfl <;> simp [cut]
  intro w ew
  obtain ⟨z,n,rfl⟩ := Option.map_eq_some_iff.mp ew
  rcases hb _ n with mem|⟨c,mc,pt⟩
  · left;rw [everything];exact List.mem_map_of_mem mem
  refine .inr ⟨cut a c,?_,?_⟩
  · exact List.map_append.symm ▸ List.mem_map_of_mem mc
  rcases pt with rfl|rfl <;> simp [cut]

theorem facts (ok : Log.Facts x b h z) : Log.Facts (data a x) b h (site a z) := by
  refine ⟨stored a ok.low,stored a ok.high,ok.closed,?_,ok.sub.map (loc a),?_,?_,?_,ok.storage,?_⟩
  · intro t m
    obtain ⟨o,e,rfl⟩ := Option.map_eq_some_iff.mp m
    exact ⟨(ok.owner _ e).1,ownerAt a (ok.owner _ e).2⟩
  · intro nil
    obtain ⟨l,r,eq,lo,hi⟩ := ok.span (by simpa [site] using nil)
    refine ⟨l.map (loc a),r.map (loc a),?_,?_,?_⟩
    · simp [data,Relabel.data,eq,site]
    · rw [site,← List.map_append,List.head?_map,lo];rfl
    rw [site,← List.map_append,List.getLast?_map,hi];rfl
  · obtain ⟨r,e⟩ := ok.keys
    refine ⟨r,?_⟩
    rw [site,List.map_map];exact e
  · rw [entries];exact ok.tree
  simpa [siteReserve,site] using ok.reserve

theorem files (p : Log.Files x h) (e : ∀ i ∈ x.both.flatMap SiteData.ids, g.lookup i = h.lookup i) :
    Log.Files (data a x) g := by
  constructor
  · intro d
    obtain ⟨k,st,sub⟩ := p.stack d
    refine ⟨_,stack a st,?_⟩
    intro i r lk
    have m := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
    rw [st.inv.keys,List.mem_toFinset] at m
    obtain ⟨z,n,s⟩ := List.mem_flatMap.mp m
    rw [e i (List.mem_flatMap.mpr ⟨_,Log.both n,s⟩)]
    exact sub _ _ lk
  intro d z m
  obtain ⟨v,n,rfl⟩ := List.mem_map.mp m
  exact facts a ((p.facts _ _ n).move (fun i s => e i (Log.member (Log.both n) s)))

end Incident
end DCH.Unified.Merger.DisjointCoreCreate
