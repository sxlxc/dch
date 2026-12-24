module

public import DCH.Unified.Merger.MergerReplace.Incoming
public import DCH.Unified.Merger.MergerReplace.WireViews
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical


namespace Wire

private theorem rows_insert_union_right {h g : Rows 10} {i : ℕ} {r : Row}
    (n : i ∉ h) : (h ∪ g).insert i r = h ∪ g.insert i r := by
  apply Finmap.ext_lookup
  intro j
  by_cases e : j = i
  · subst j; rw [Finmap.lookup_insert,Finmap.lookup_union_right n,Finmap.lookup_insert]
  rw [Finmap.lookup_insert_of_ne _ e]
  by_cases m : j ∈ h
  · rw [Finmap.lookup_union_left m,Finmap.lookup_union_left m]
  rw [Finmap.lookup_union_right m,Finmap.lookup_union_right m,Finmap.lookup_insert_of_ne _ e]

variable {d : Directory} {I : Inputs} {loc : LocatorTable} {core h f : Rows 10}
    {s : State} {band root : ℕ} {v : Row}

theorem core_runs (rep : CoreRep d root I loc core)
    (heap : s.heap = core ∪ f) (dis : core.Disjoint f)
    (ptr : s.reg 9 = .ptr band) (hdr : s.heap.lookup band = some v) (field : v 0 = .ptr root) :
    ∃ t g, both.Runs s t (7*(I.left.length+I.right.length)+17) s.size ∧
      t.heap = g ∪ f ∧ Edit core g ∧ CoreRep d root I loc g ∧
      Access g root I loc ∧ t.reg 9 = .ptr band ∧ t.reg 0 = s.reg 0 := by
  obtain ⟨A,B,out,a,b,load,chg,sub,vis,rfl,free,rfl,src⟩ := rep.graph
  let row := CertRefine.directoryRow (head A) (head B) (head out)
  have rd : s.heap.lookup root = some row := by
    rw [heap,← Finmap.insert_union,Finmap.lookup_insert]
  have sep : b.Disjoint (f.insert root row) := by
    intro i m k
    rcases Finmap.mem_insert.mp k with rfl|n
    · exact free m
    exact dis _ (Finmap.mem_insert.mpr (.inr m)) n
  rw [← Finmap.insert_union,rows_insert_union_right free] at heap
  have x : row 0 = head A := by simp [row,CertRefine.directoryRow]
  have y : row 1 = head B := by simp [row,CertRefine.directoryRow]
  obtain ⟨t,g,run,out',edit,pa,pb,top,keep⟩ := both_runs load chg heap sep ptr hdr field rd x y
  have fresh : root ∉ g := fun m => free (Finmap.mem_keys.mp (edit.keys ▸ Finmap.mem_keys.mpr m))
  have mod := edit.insert row root
  rw [← rows_insert_union_right fresh,Finmap.insert_union] at out'
  refine ⟨t,_,run,out',mod,⟨⟨A,B,out,a,g,load,edit.changed chg,sub,vis,rfl,fresh,rfl,
    mod.source src⟩,?_,rep.bases.2⟩,access load chg sub vis free edit pa pb ⟨x,y⟩,top,keep⟩
  rw [mod.keys]
  exact rep.bases.1

theorem Edit.sealed {g : Rows 10} (a : Edit h g) (x : Sealed d I h) : Sealed d I g := by
  intro i v lk j k ptr
  have m : i ∈ h.keys := a.keys ▸ Finmap.mem_of_lookup_eq_some lk
  obtain ⟨r,l⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
  obtain ⟨u,rd,eq,z⟩ := a.read _ _ l
  obtain rfl := Option.some.inj (rd.symm.trans lk)
  rw [a.keys]
  by_cases e : j = 6
  · subst j
    rcases z with z | z
    · exact x _ _ l _ _ (z.symm.trans ptr)
    exact .inl (z _ ptr)
  exact x _ _ l _ _ ((eq _ e).symm.trans ptr)

/-- Only the predecessor slots of the source occurrences are overwritten.
The old field-zero link from the band directory still reaches the core. -/
theorem runs (rep : CertifiedBands d band I loc h) (heap : s.heap = h ∪ f)
    (dis : h.Disjoint f) (ptr : s.reg 9 = .ptr band) :
    ∃ t g, both.Runs s t (7*(I.left.length+I.right.length)+17) s.size ∧
      t.heap = g ∪ f ∧ g.Disjoint f ∧ Edit h g ∧ CertifiedBands d band I loc g ∧
      Attached g band I loc ∧ t.reg 9 = .ptr band ∧ t.reg 0 = s.reg 0 := by
  obtain ⟨a,aux,root,row,core,z,fresh,blocks,sep,rfl⟩ := rep.layout.parts
  have rd : (aux ∪ a.insert band row).lookup band = some row := under sep (Finmap.lookup_insert _)
  have lk : s.heap.lookup band = some row := by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
  have part : a.Disjoint (aux ∪ f) := fun i m k => by
    have hit : i ∈ a.insert band row := Finmap.mem_insert.mpr (.inr m)
    rcases Finmap.mem_union.mp k with n|n
    · exact sep _ n hit
    exact dis _ (Finmap.mem_union.mpr (.inr hit)) n
  rw [rows_union_comm sep,rows_union_assoc,← Finmap.insert_union,rows_insert_union_right fresh] at heap
  obtain ⟨t,b,run,out,edit,ready,access',top,keep⟩ := core_runs core heap
    (fun i m k => (Finmap.mem_insert.mp k).elim (fun e => fresh (e ▸ m)) (part i m)) ptr lk z
  have new : band ∉ b := fun m => fresh (Finmap.mem_keys.mp (edit.keys ▸ Finmap.mem_keys.mpr m))
  have mod := edit.insert row band
  have away := rows_disjoint_comm (mod.sep (rows_disjoint_comm sep))
  have change := mod.extend (rows_disjoint_comm sep)
  rw [rows_union_comm (rows_disjoint_comm sep),rows_union_comm (rows_disjoint_comm away)] at change
  rw [← rows_insert_union_right new,Finmap.insert_union,← rows_union_assoc,
    rows_union_comm (rows_disjoint_comm away)] at out
  have head' : (aux ∪ b.insert band row).lookup band = some row := under away (Finmap.lookup_insert _)
  refine ⟨t,_,run,out,change.sep dis,change,⟨⟨b,aux,root,row,ready,z,new,blocks,away,rfl⟩,?_,change.sealed rep.safe,?_⟩,
    ⟨root,row,head',z,access'.mono ?_⟩,top,keep⟩
  · obtain ⟨v,bs,cs,l,r,u,w⟩ := rep.families
    obtain rfl := Option.some.inj (l.symm.trans rd)
    exact ⟨_,bs,cs,head',change.family r,change.family u,w⟩
  · rw [change.keys];exact rep.size
  intro i v l
  exact under away ((Finmap.lookup_insert_of_ne _ (fun (e : i = band) =>
    new (e ▸ Finmap.mem_iff.mpr ⟨_,l⟩))).trans l)

end Wire

end DCH.Unified.Merger.MergerReplace
