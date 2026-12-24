module
public import DCH.Unified.Merger.DisjointCoreCreate.RayRestrict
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

open DCH.JoinDelete.Physical (Directory)
open MergerReplace.Search (atAddr model node)
open MergerBands.Renew (Cursor)
open SymbolicCreate (TaggedPointRow HeapSub)
open TieBookWrapper (Name)
namespace Origins
open MergerInit.Retain

variable {x : Data} {I : Inputs} {d : Directory} {s : Bank} {f h g : Heap} {b : Bool}
  {u : Name}


def cacheFor (vs : List Loc) : Caches := fun p =>
  if e : ∃ v ∈ vs, v.point = p then e.choose.cache else 0

theorem cache_eq {vs : List Loc} (nd : (vs.map Loc.point).Nodup) {v : Loc} (m : v ∈ vs) :
    cacheFor vs v.point = v.cache := by
  have e : ∃ w ∈ vs, w.point = v.point := ⟨_,m,rfl⟩
  rw [cacheFor,dite_eq_left e,List.inj_on_of_nodup_map nd e.choose_spec.1 m e.choose_spec.2]

def book (I : Inputs) (x : Data) (b : Bool) : Book :=
  ⟨cacheFor (x.lane (!b)),MergerInit.greedy none (MergerInit.Ray.stream I b)⟩

theorem source_nodes (lane_ : Lane x h b) (nd : ((x.lane b).map Loc.point).Nodup) :
    ∃ base, Source (cacheFor (x.lane b)) base h ∧
      Cursor base (front ((x.lane b).map Loc.node)) ((x.lane b).map Loc.point) := by
  obtain ⟨base,sub,eq,only⟩ := restrictNodes h ((x.lane b).map Loc.node)
  refine ⟨_,⟨sub,?_⟩,restricted lane_ eq⟩
  rintro w p ⟨i,rfl,r,lk,X,Y,Z⟩
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp (only _ (Finmap.mem_of_lookup_eq_some lk))
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  let xs := x.lane b
  let ps := xs.map Loc.point
  have rd := lane_.tagged.nodeRow i (by change i < ps.length;simpa [ps,xs] using hi)
  rw [show atAddr ((x.lane b).map Loc.node) i = (x.lane b)[i].node by simp [atAddr,hi]] at rd
  have rr := Option.some.inj ((sub _ _ lk).symm.trans rd)
  subst r
  change Word.scalar (node ps i).pt.1 = .scalar p.pt.1 at X
  change Word.scalar (node ps i).pt.2 = .scalar p.pt.2 at Y
  change Word.scalar (node ps i).tag.code = .scalar p.tag.code at Z
  simp only [Word.scalar.injEq,Nat.cast_inj] at X Y Z
  have pt := Prod.ext X Y
  have tag := Tag.code_injective Z
  have same : node ps i = p := by
    generalize node ps i = m at pt tag ⊢
    cases m;cases p;simp_all only
  rw [show node ps i = (x.lane b)[i].point by simp [node,ps,xs,hi]] at same
  subst p
  obtain ⟨_,_,_,u,v,_,cell⟩ := lane_.cells i hi
  refine ⟨_,_,_,_,rfl,rd,?_,cell,?_⟩
  · change Word.ptr (atAddr ((x.lane b).map Loc.addr) i) = _
    simp [atAddr,hi]
  rw [cache_eq nd (List.getElem_mem hi)]
  rfl

theorem extendSource {C : Caches} (a : Source C f h) (inc : HeapSub h g) : Source C f g := by
  refine ⟨fun i r lk => inc i r (a.inc i r lk),fun p => ?_⟩
  obtain ⟨i,r,j,u,e,l,v,k,t⟩ := a.ref p
  exact ⟨_,_,_,_,e,inc _ _ l,v,inc _ _ k,t⟩

end Origins
end DCH.Unified.Merger.DisjointCoreCreate
