module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexSpace
import Mathlib.Tactic

/-! Requests are determined by selected endpoints, the incident table, and explicit shortcut routes. Each probe reads only rows outside both index arrays. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row)
open DisjointCoreCreate.Incident (Read)
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace Indexing

def writes (M : Layout) (z : SiteData) (d : Bool) (i : ℕ) : List Word :=
  let b := z.endAt d
  if b.kind = .established then match b.line with
    | some l => if l.hitB.isSome then
        if (l.route.getD (M.index (l.hitA.getD b.vertex))) = i then [.ptr z.addr] else []
      else []
    | none => []
  else []

def requests (M : Layout) (ss : List SiteData) (i : ℕ) :=
  ss.flatMap fun z => writes M z false i ++ writes M z true i

def Steady (M : Layout) (h g : Heap) :=
  g.keys = h.keys ∧ ∀ i, ¬ M.mutable i → g.lookup i = h.lookup i


variable {M : Layout} {h g k : Heap} {i j n : ℕ} {r : Row} {z : SiteData} {d : Bool}
  {us vs : List Reindex.Update} {ss : List SiteData} {w : Word} {p q : ℕ → List Word}


theorem Only.append (a : Only M us) (b : Only M vs) : Only M (us ++ vs) := by
  intro u m
  exact (List.mem_append.mp m).elim (a u) (b u)

theorem Only.keeps (h : Heap) (a : Only M us) : Steady M h (Reindex.apply h us) :=
  ⟨Reindex.keys ..,fun _ off => Reindex.away (fun u m eq => off (eq ▸ a u m))⟩

theorem Steady.trans (a : Steady M h g) (b : Steady M g k) : Steady M h k :=
  ⟨b.1.trans a.1,fun i off => (b.2 i off).trans (a.2 i off)⟩

theorem Steady.read (a : Steady M h g) (m : ¬ M.mutable i) {j : Fin 10}
    (rd : Read h i j w) : Read g i j w := by
  obtain ⟨r,lk,eq⟩ := rd
  exact ⟨r,(a.2 i m).trans lk,eq⟩

theorem Steady.mem (a : Steady M h g) (m : i ∈ h) : i ∈ g := by
  rwa [←Finmap.mem_keys,a.1,Finmap.mem_keys]

theorem Steady.refl (M : Layout) (h : Heap) : Steady M h h := ⟨rfl,fun _ _ => rfl⟩

theorem origin_book (ok : M.cut i = false) (d : Bool) (live : i ∈ h) :
    Books M h (updField h (some i) (if d then 4 else 5) (.ptr n)) (fun _ => []) := by
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp live
  intro j
  by_cases e : i = j
  · subst j
    simp only [busy,updField_lookup_self _ _ rd,rd,Option.map_some,Option.getD_some,fields,ok,
      Bool.false_eq_true,ite_false,List.nil_append]
    cases d <;> simp +decide [four,edgeFields]
  simp only [busy,updField_lookup_ne _ _ (mt Option.some.inj e),List.nil_append,List.Perm.refl]

structure Origin (M : Layout) (h : Heap) (v : Loc) : Prop where
  ptr : Read h v.addr 6 (.ptr (M.index v))
  live : M.index v ∈ h
  active : M.mutable (M.index v)
  edge : M.cut (M.index v) = false
  stable : ¬ M.mutable v.addr

structure Target (M : Layout) (h : Heap) (l : Line) : Prop where
  cell : h.lookup l.addr = some (lineRow l)
  stable : ¬ M.mutable l.addr
  dest : l.hitB.isSome → match l.route with
    | none => ∃ v ∈ l.hitA, Read h v.cache 6 (.ptr v.addr) ∧
        ¬ M.mutable v.cache ∧ Origin M h v
    | some i => i ∈ h ∧ M.mutable i ∧ M.cut i = true

structure Endpoint (M : Layout) (h : Heap) (z : SiteData) (d : Bool) : Prop where
  ptr : Read h z.addr (if d then 3 else 2) (.ptr (z.endAt d).addr)
  stable : ¬ M.mutable z.addr
  bound : h.lookup (z.endAt d).addr = some (boundRow (z.endAt d))
  off : ¬ M.mutable (z.endAt d).addr
  ready : (z.endAt d).kind = .established → Origin M h (z.endAt d).vertex ∧
    ∃ l ∈ (z.endAt d).line, Target M h l

theorem Origin.keep {v : Loc} (a : Origin M h v) (keep : Steady M h g) :
    Origin M g v := ⟨keep.read a.stable a.ptr,keep.mem a.live,a.active,a.edge,a.stable⟩

theorem Target.keep {l : Line} (a : Target M h l) (keep : Steady M h g) : Target M g l := by
  refine ⟨(keep.2 _ a.stable).trans a.cell,a.stable,?_⟩
  intro hit
  have dest := a.dest hit
  cases e : l.route <;> rw [e] at dest
  · obtain ⟨v,hv,rd,off,origin⟩ := dest
    exact ⟨v,hv,keep.read off rd,off,origin.keep keep⟩
  exact ⟨keep.mem dest.1,dest.2⟩

theorem Endpoint.keep (a : Endpoint M h z d) (keep : Steady M h g) : Endpoint M g z d := by
  refine ⟨keep.read a.stable a.ptr,a.stable,(keep.2 _ a.off).trans a.bound,a.off,?_⟩
  intro p
  obtain ⟨org,l,m,hit⟩ := a.ready p
  exact ⟨org.keep keep,l,m,hit.keep keep⟩

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
