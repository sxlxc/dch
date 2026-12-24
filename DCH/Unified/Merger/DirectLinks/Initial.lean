module

public import DCH.Unified.Merger.DirectLinks.Lane
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Start
open Release (reachable cache ids)

variable {d : Directory} {I : Inputs} {dir phi : ℕ} {loc : LocatorTable} {h : Rows 10}

theorem restrict {g k b : Rows 10} (dis : g.Disjoint k) (sub : Seed.Contains b k) :
    g.Disjoint b := by
  intro i m n
  obtain ⟨r,l⟩ := Finmap.mem_iff.mp n
  exact dis _ m (Finmap.mem_of_lookup_eq_some (sub _ _ l))

theorem Published.fresh (rep : PhysRep d dir I loc phi h) (a : Published d dir I loc h) :
    ∃ xs ys, Fresh d dir I loc phi h xs ys := by
  obtain ⟨band,base,index,x,l,r,ns,ms,bands,opened,⟨link,rd,hd⟩,left,right,dr,dl,n,heap⟩ := a
  obtain ⟨mid,firstPtr,tail,added,second⟩ := opened
  obtain ⟨j,row,w,items,p,t,rfl,lookup,_,finger,shape,data,child,free,bm⟩ := added
  obtain ⟨i,rr,z,other,q,u,addr,read,next,tip,tree,tag,sub,away,mx⟩ := second
  obtain rfl := Word.ptr.inj addr
  obtain rfl := Option.some.inj (rd.symm.trans read)
  have union : Seed.Contains (r ∪ (l ∪ x)) h := by
    intro i v lk
    rw [heap,Finmap.lookup_insert_of_ne _ (show i ≠ dir from fun e =>
      n (e ▸ Finmap.mem_of_lookup_eq_some lk)),lk]
  have leftIn : Seed.Contains l h := fun _ _ e => union _ _ (under dr
    ((Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some e)).trans e))
  have rightIn : Seed.Contains r h := fun _ _ e => union _ _
    ((Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some e)).trans e)
  have ix : Seed.Contains x h := fun _ _ e => union _ _ (under dr (under dl e))
  have ih : Seed.Contains base h := fun _ _ e => ix _ _ (mx _ _ (bm _ _ e))
  obtain ⟨root,core,bandRow,baseRead,ptr,rep',cc⟩ := bands.core
  obtain ⟨A,B,out,raw,b,load,chg,contained,vis,rfl,nr,rfl,_⟩ := rep'.graph
  have cb : Seed.Contains b base := fun i v lk => cc i v
    ((Finmap.lookup_insert_of_ne _ (fun (e : i = root) => nr (e ▸ Finmap.mem_of_lookup_eq_some lk))).trans lk)
  have inc : Seed.Contains b h := fun _ _ e => ih _ _ (cb _ _ e)
  have xb : Seed.Contains b x := fun _ _ e => mx _ _ (bm _ _ (cb _ _ e))
  obtain ⟨ta,tb,keys,nd⟩ := reachable load chg
  obtain ⟨leftRaw,rightRaw,rfl,sep,ca,cb'⟩ := load.parts
  obtain ⟨xs,v,ax,ln,sx,fx,fp,i₁,i₂,rx,ry,px,lx,tx,ly,ty⟩ :=
    assemble (I:=I) (side:=false) ca (fun _ _ => under sep) chg inc ta left leftIn
      (restrict dl xb) shape (Build.promote data ih) (fun _ _ e => ix _ _ (mx _ _ (child _ _ e)))
      (restrict free cb)
  obtain ⟨ys,y,ay,rn,sy,fy,gp,j₁,j₂,rx',ry',py,lx',tx',ly',ty'⟩ :=
    assemble (I:=I) (side:=true) cb' (fun _ _ e =>
      (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some e)).trans e) chg inc tb right rightIn
      (restrict (rows_disjoint_union_right.mp dr).2 xb) tree (Build.promote tag ih)
      (fun _ _ e => ix _ _ (sub _ _ e)) (restrict away (fun _ _ e => bm _ _ (cb _ _ e)))
  have lr : h.lookup dir = some (header index ns ms) := by rw [heap,Finmap.lookup_insert]
  have eq : addresses (xs ++ ys) = ids (cache b) A ++ ids (cache b) B := by
    rw [← ax.cells,← ay.cells];exact List.flatMap_append
  have named := table_named vis
  refine ⟨xs,ys,rep,⟨root,_,⟨index,band,_,_,_,lr,rfl,ix _ _ rd,hd,ih _ _ baseRead,ptr⟩,
    ih _ _ (cc _ _ (Finmap.lookup_insert _)),ax.start.symm,ay.start.symm,?_⟩,ln,rn,
    ⟨v,y,⟨index,j,i₁,i₂,j₁,j₂,_,_,_,_,_,_,lr,rfl,px,py,ix _ _ rd,next,tip.trans gp,
      ix _ _ (mx _ _ lookup),finger.trans fp,lx,tx,ly,ty,lx',tx',_,ly',ty'⟩,sx,sy⟩,
    eq.symm ▸ nd,?_,?_,?_⟩
  · change head out = _
    rw [← vis,List.map_map]
    cases out with
    | nil => rfl
    | cons c cs => exact congrArg Word.ptr (named c (.head _))
  · intro a m
    have both : a.node ∉ b ∧ a.leaf ∉ b := (List.mem_append.mp m).elim (fx a) (fy a)
    rw [eq,← List.mem_toFinset,← List.mem_toFinset,keys]
    exact both
  · intro p m
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (vis.symm ▸ m : p ∈ out.map Cell.point)
    rcases List.mem_append.mp (contained mc) with x|x
    · obtain ⟨z,k,u,t⟩ := ax.named _ x
      exact ⟨z,List.mem_append_left _ k,t,u.trans (named _ mc)⟩
    obtain ⟨z,k,u,t⟩ := ay.named _ x
    exact ⟨z,List.mem_append_right _ k,t,u.trans (named _ mc)⟩
  intro a m
  rcases List.mem_append.mp m with m|m
  · exact (ax.detail _ m).2.2.2
  exact (ay.detail _ m).2.2.2

end Start

end DCH.Unified.Merger.DirectLinks
