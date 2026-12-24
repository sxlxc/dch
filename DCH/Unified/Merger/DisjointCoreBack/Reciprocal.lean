module
public import DCH.Unified.Merger.DisjointCoreBack.Rim
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open DisjointCoreFront DisjointCoreCreate
open Archive Bridge
open MergerReplace.Search (atAddr)

variable {p : Plan} {x : Data} {z : Job} {h H : Heap} {qs : List GuardWindow.Queue.Ticket} {rs : List SearchResult}

theorem Joined.ports (a : Joined p qs rs H) (m : z ∈ p.jobs) : z.Ports p.x := by
  obtain ⟨_,_,_,⟨_,_,⟨_,_,_,jobs,_⟩,_⟩,_⟩ := a.rows
  suffices ∀ {zs ps}, BoundJobs p.x p.frame zs ps → z ∈ zs → z.Ports p.x from this jobs m
  intro zs ps
  induction zs generalizing ps with
  | nil => simp
  | cons j zs ih =>
    intro l n
    cases ps with
    | nil => contradiction
    | cons q ps =>
      rcases List.mem_cons.mp n with rfl|t
      · exact l.1.ports
      exact ih l.2 t

theorem adjacent {vs : List Loc} {u v : Loc} (m : (u,v) ∈ mixed vs) : Consecutive vs u v := by
  induction vs with
  | nil => contradiction
  | cons a vs ih =>
    cases vs with
    | nil => contradiction
    | cons b bs =>
      have tail (n : (u,v) ∈ mixed (b::bs)) : Consecutive (a::b::bs) u v := by
        obtain ⟨l,r,e⟩ := ih n
        exact ⟨a::l,r,congrArg (List.cons a) e⟩
      change (u,v) ∈ mixedFrom a (b::bs) at m
      rw [mixedFrom] at m
      split at m
      · exact tail m
      rcases List.mem_cons.mp m with eq|n
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ⟨[],bs,rfl⟩
      exact tail n

structure Retained (p : Plan) (x : Data) : Prop where
  nodes : ∀ b, DisjointCoreFront.nodes x b = DisjointCoreFront.nodes p.x b
  owners : ∀ z ∈ p.jobs, ∃ s ∈ x.both, s.addr = z.site.addr ∧ ∃ o ∈ s.owner,
    ownerRow o s.addr = ownerRow (z.owner o.addr) z.site.addr ∧
    x.discoverable z.west.lane o.left s ∧ x.discoverable z.east.lane o.right s

theorem Retained.atIndex (a : Retained p x) (nd : (x.all.map Loc.node).Nodup)
    {b i} (n : i < (path p.x b).length) {v : Loc} (m : v ∈ x.all)
    (e : v.node = addr p.x b i) : (x.lane b)[i]? = some v := by
  rw [path_length,← a.nodes] at n
  have lt : i < (x.lane b).length := by simpa [DisjointCoreFront.nodes] using n
  rw [addr,← a.nodes,atAddr,List.getElem?_eq_getElem n] at e
  rw [List.getElem?_eq_getElem lt]
  exact congrArg some (List.inj_on_of_nodup_map nd (inAll (List.getElem_mem lt)) m
    (by simpa [DisjointCoreFront.nodes] using e.symm))

theorem Retained.witness (a : Retained p x) (run : Joined p qs rs H)
    (body : Assembled x h) (files : Log.Files x h) (m : z ∈ p.jobs) :
    Witness x false z.west ∧ Witness x true z.east := by
  obtain ⟨s,n,_,o,k,row,l,r⟩ := a.owners _ m
  obtain ⟨b,mb⟩ := Log.group n
  have owner := ((files.facts b _ mb).owner o k).2
  obtain ⟨left,right,low,high⟩ := owner.members body.hull
  obtain ⟨_,_,_,_,_,_,_,_,_,_,pair⟩ := owner.lines
  have diff : o.left.side ≠ o.right.side := by
    rw [(mixed_mem pair.mixed).2.2];cases o.left.side <;> decide
  have nd := body.unique
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
  have uniq := nd.1.1.2.1
  obtain ⟨w,e,ls,ld,rs',rd⟩ := run.ports m
  have eq (j : Fin 10) := congrFun row j
  have v0 : o.left.node = z.l.node := Word.ptr.inj (eq 0)
  have v1 : o.right.node = z.r.node := Word.ptr.inj (eq 1)
  have v2 : o.leftSrc.node = z.a.node := Word.ptr.inj (eq 2)
  have v3 : o.rightSrc.node = z.b.node := Word.ptr.inj (eq 3)
  exact ⟨⟨s,n,o,k,diff,adjacent pair.mixed,l,a.atIndex uniq w.1 low (v2.trans ls),a.atIndex uniq w.2.1 left (v0.trans ld)⟩,
    ⟨s,n,o,k,diff,adjacent pair.mixed,r,a.atIndex uniq e.1 high (v3.trans rs'),a.atIndex uniq e.2.1 right (v1.trans rd)⟩⟩

end DCH.Unified.Merger.DisjointCoreBack
