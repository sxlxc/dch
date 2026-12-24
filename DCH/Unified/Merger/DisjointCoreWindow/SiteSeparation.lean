module
public import DCH.Unified.Merger.DisjointCoreWindow.MarkedRetire
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.CutList
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath Scrubbing TaggedLane
open DCH.JoinDelete.Physical (Directory)

def siteRows (x : Data) := x.both.flatMap fun z => (unowned z).ids

def Safe (x : Data) (h : Heap) (q : Loc) :=
  ∀ i ∈ siteRows x, i ≠ q.node ∧ i ≠ q.cache ∧ i ≠ q.addr ∧
    ∀ row, h.lookup q.addr = some row → row 6 ≠ .ptr i

variable {x : Data} {h g k w f saved : Heap} {v s : Store R_win 10} {r : ℕ} {q : Loc}
  {base tab : IncidentTable} {dead : Finset ℕ} {i : ℕ}

private theorem divide (zs : List SiteData) :
    (zs.flatMap SiteData.ids).Perm
      (zs.flatMap (fun z => (unowned z).ids) ++ (zs.filterMap SiteData.owner).map OwnerRec.addr) := by
  induction zs with
  | nil => exact .nil
  | cons z zs ih =>
    have split : z.ids.Perm ((unowned z).ids ++ (z.owner.map OwnerRec.addr).toList) := by
      simp only [SiteData.ids,unowned,Option.map_none,Option.toList_none,List.append_nil]
      have swap (l u v : List ℕ) : (l ++ u ++ v).Perm (l ++ v ++ u) := by
        rw [List.append_assoc,List.append_assoc l v]
        exact List.perm_append_comm.append_left _
      exact swap _ _ _
    rw [List.flatMap_cons,List.flatMap_cons]
    refine (split.append ih).trans ?_
    cases e : z.owner with
    | none => simp [e]
    | some o =>
      simp only [List.filterMap_cons,e,Option.map_some,Option.toList_some,List.map_cons,
        List.append_assoc,List.cons_append,List.nil_append]
      exact List.Perm.append_left _ List.perm_middle.symm

theorem in_sites (m : i ∈ siteRows x) : i ∈ x.both.flatMap SiteData.ids :=
  (divide _).mem_iff.mpr (List.mem_append_left _ m)

theorem old_safe (live : LiveGraph x r h g base) (log : ReleaseLog x g base ∅ k tab dead)
    (m : q ∈ x.all) {a : Loc} (node : a.node = q.node) (cache : a.cache = q.cache)
    (loc : a.addr = q.addr) {row : Row} (rd : w.lookup a.addr = some row)
    (inc : row 6 = .ptr (tab q).addr) : Safe x w a := by
  intro j hit
  have off : OutsideLane x j := fun n =>
    (List.nodup_append.mp (List.nodup_cons.mp live.graph.unique).2).2.2 _
      (List.mem_append_left _ n) _ (in_sites hit) rfl
  refine ⟨fun e => off ((e.trans node).symm ▸ node_key m),
    fun e => off ((e.trans cache).symm ▸ cache_key m),
    fun e => off ((e.trans loc).symm ▸ loc_key m),?_⟩
  intro u read eq
  obtain rfl := Option.some.inj (read.symm.trans rd)
  have tag := tag_site live log (in_sites hit)
  rw [Word.ptr.inj (eq.symm.trans inc),tag_incident live log m] at tag
  contradiction

theorem site_stays {D : Directory} {cost : ℕ} {I : Inputs} {K : Finset Point}
    {u : Name} {b : Bool} {p : Point} {a : Anchors} {lo hi : Loc} {pkt : Word}
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (m : i ∈ siteRows x) : i ∈ stripped a (scrubIncident v (tab a.pivot)) w := by
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  obtain ⟨old,_,_,_,_,_,_,live,log,idx,det,_⟩ := st.history
  have mp := inAll (anchor_lane prep.near (by simp : a.pivot ∈ [lo,a.pivot,hi]))
  have nd := List.nodup_append.mp (List.nodup_cons.mp live.graph.unique).2
  have off : OutsideLane x i := fun n => nd.2.2 _ (List.mem_append_left _ n) _ (in_sites m) rfl
  have ne : i ≠ (scrubIncident v (tab a.pivot)).addr := by
    have tag := tag_site live log (in_sites m)
    change i ≠ (tab a.pivot).addr
    intro eq;rw [eq,tag_incident live log mp] at tag;contradiction
  simp only [stripped,Anchors.rest,Finmap.mem_erase]
  refine ⟨fun e => off (e.symm ▸ loc_key mp),fun e => off (e.symm ▸ cache_key mp),
    fun e => off (e.symm ▸ node_key mp),ne,?_⟩
  rw [← Finmap.mem_keys,det.keys,idx.keys,log.keys,Finset.mem_sdiff]
  constructor
  · apply Finmap.mem_keys.mpr
    apply live.placed.old
    rw [← Finmap.mem_keys,live.graph.cover,List.mem_toFinset]
    exact .tail _ (List.mem_append_right _ (in_sites m))
  intro hit
  obtain ⟨o,mo,rfl⟩ := Finset.mem_image.mp hit
  exact (List.nodup_append.mp ((divide _).nodup_iff.mp nd.2.1)).2.2 _ m _
    (List.mem_map_of_mem (owners_mem mo)) rfl

theorem Safe.move (safe : Safe x h q) {row : Row} (rd : h.lookup q.addr = some row)
    (rd' : g.lookup q.addr = some row) : Safe x g q := by
  intro i m
  obtain ⟨a,b,c,d⟩ := safe i m
  exact ⟨a,b,c,fun _ read => d _ (rd.trans (rd'.symm.trans read))⟩

theorem patch_safe {xs ys : List Loc} {a b : Loc} {e : Option Endpoints}
    (o : Joined w h k xs ys a b e) (incl : ∀ i ∈ siteRows x, i ∈ h)
    (part : Split g (linked (k ∪ h) (pins a) (pins b) e) f) (mq : q ∈ ys) : Safe x g q := by
  obtain ⟨⟨_,cache,_⟩,u,⟨⟨row,loc,key,_⟩,rec_⟩,_⟩ := o.patch _ mq
  obtain ⟨_,rd,six,_⟩ := stable_link (a:=pins a) (b:=pins b) (e:=e)
    _ _ (TieBookWrapper.leftRead (f:=h) loc)
  intro i hit
  have mem := incl i hit
  have avoid := o.old_away mem mq
  refine ⟨avoid.2,fun eq => o.dis _ (Finmap.mem_of_lookup_eq_some cache) (eq ▸ mem),avoid.1,?_⟩
  intro r lookup eq
  obtain rfl := Option.some.inj (lookup.symm.trans (part.read rd))
  have diff := Word.ptr.inj (eq.symm.trans (six.trans key))
  exact o.dis _ (Finmap.mem_of_lookup_eq_some rec_) (diff ▸ mem)

end DCH.Unified.Merger.DisjointCoreWindow.CutList
